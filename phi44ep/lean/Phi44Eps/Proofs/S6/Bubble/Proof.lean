module

public import Phi44Eps.Statements.S6.BubbleStatements
import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeLaws.Coupling
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S6.Bubble.Finite
import Phi44Eps.Proofs.S6.Cube.Tails
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Proposition 6.1, the coupling and the bubble (paper, line 1142; proof lines 1184–1202)

The bounds of `Bubble.ferro_bounds` hold on every torus, since its translations preserve the couplings. As the side of the torus tends to infinity, the susceptibility, the bubble and the sum of the fourth
cumulants converge to those on `ℤ³` by Lemma 5.8(ii): the laws on tori are regarded as laws of fields on `ℤ³`, and all three sums converge in `ℓ¹`.

* `couplingBubble`: the target.
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Bubble

/-! ### Convergence in `ℓ¹` -/

section L1

variable {ι Y : Type*} {l : Filter ι} {f : ι → Y → ℝ} {F : Y → ℝ}

/-- Convergence in `ℓ¹` gives convergence of the sums. -/
private theorem tendsto_tsum_of_l1 (hF : Summable F) (h : Tendsto (fun i => ∑' x, ENNReal.ofReal |f i x - F x|) l (𝓝 0)) :
    Tendsto (fun i => ∑' x, f i x) l (𝓝 (∑' x, F x)) := by
  have h1 : Tendsto (fun i => (∑' x, ENNReal.ofReal |f i x - F x|).toReal) l (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h1)
  filter_upwards [h.eventually_lt_const ENNReal.zero_lt_top] with i hi
  have hs : Summable fun x => |f i x - F x| := (ENNReal.summable_toReal hi.ne).congr fun x => ENNReal.toReal_ofReal (abs_nonneg _)
  have hf : Summable (f i) := (hs.of_abs.add hF).congr fun x => sub_add_cancel _ _
  rw [← hf.tsum_sub hF, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)]
  exact norm_tsum_le_tsum_norm hs

/-- Convergence in `ℓ¹` gives convergence of the squares in `ℓ¹`. -/
private theorem tendsto_sq_of_l1 (hF : Summable F) (h : Tendsto (fun i => ∑' x, ENNReal.ofReal |f i x - F x|) l (𝓝 0)) :
    Tendsto (fun i => ∑' x, ENNReal.ofReal |f i x ^ 2 - F x ^ 2|) l (𝓝 0) := by
  set M := ∑' x, |F x|
  have hM (x : Y) : |F x| ≤ M := hF.abs.le_tsum x fun _ _ => abs_nonneg _
  have h1 : Tendsto (fun i => ENNReal.ofReal (1 + 2 * M) * ∑' x, ENNReal.ofReal |f i x - F x|) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + 2 * M)) h (.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (.of_forall fun _ => zero_le) ?_
  filter_upwards [h.eventually_le_const (zero_lt_one : (0 : ℝ≥0∞) < 1)] with i hi
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have h2 : |f i x - F x| ≤ 1 := by
    have := (ENNReal.le_tsum (f := fun x => ENNReal.ofReal |f i x - F x|) x).trans hi
    rwa [ENNReal.ofReal_le_one] at this
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  rw [← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sq_sub_sq, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |f i x + F x| = |(f i x - F x) + 2 * F x| := by ring_nf
    _ ≤ |f i x - F x| + |2 * F x| := abs_add_le _ _
    _ ≤ 1 + 2 * M := by rw [abs_mul, abs_two]; linarith [hM x]

end L1

/-! ### Sums over the torus as sums over the cube -/

section Torus

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}

private theorem cube_zero : InTorusCube N 0 := FiniteSet.inTorusCube_of_lt fun k => by
  have := NeZero.pos N
  simp only [Pi.zero_apply, abs_zero, mul_zero]
  exact_mod_cast this

omit [NeZero N] in
private theorem cube_rep (v : TorusSite N) : InTorusCube N (torusRep v) := by
  rw [InTorusCube, torusProj_torusRep]

omit [NeZero N] in
private theorem proj_zero : torusProj N 0 = 0 := by
  funext k
  simp [torusProj]

private theorem twoPoint_cube {x : Site} (hx : InTorusCube N x) :
    twoPoint (torusFieldLaw N ε g lam R 0) x = pairMoment (torusCutLawTop N ε g lam R 0) 0 (torusProj N x) := by
  have h := Limits.spinMoment_torusFieldLaw (ε := ε) (g := g) (lam := lam) (R := R) univ (x := ![0, x]) fun j _ => by
    fin_cases j
    · exact cube_zero (N := N)
    · exact hx
  rw [spinMoment_pair, spinMoment_pair] at h
  exact h.trans (congrArg (fun z => pairMoment _ z (torusProj N x)) proj_zero)

private theorem twoPoint_notMem {x : Site} (hx : ¬InTorusCube N x) : twoPoint (torusFieldLaw N ε g lam R 0) x = 0 := by
  have h := Limits.spinMoment_torusFieldLaw_of_notMem (ε := ε) (g := g) (lam := lam) (R := R) (x := ![0, x]) (mem_univ (1 : Fin 2)) hx
  rwa [spinMoment_pair] at h

/-- Sums of a function of the two-point function. -/
private theorem tsum_twoPoint (F : ℝ → ℝ) (hF : F 0 = 0) :
    ∑' x, F (twoPoint (torusFieldLaw N ε g lam R 0) x) = ∑ v, F (pairMoment (torusCutLawTop N ε g lam R 0) 0 v) := by
  rw [← tsum_fintype (L := .unconditional (TorusSite N)), ← FiniteSet.torusRep_injective.tsum_eq]
  · exact tsum_congr fun v => by rw [twoPoint_cube (cube_rep v), torusProj_torusRep]
  · intro x hx
    by_contra hc
    exact hx ((congrArg F (twoPoint_notMem fun h => hc ⟨torusProj N x, h⟩)).trans hF)

/-- The family `(0, x₂, x₃, x₄)` in the cube. -/
private def cubeFamily (N : ℕ) [NeZero N] (p : TorusSite N × TorusSite N × TorusSite N) : PinnedFamily Site 4 :=
  ⟨![0, torusRep p.1, torusRep p.2.1, torusRep p.2.2], fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    rfl⟩

private theorem cubeFamily_injective : Function.Injective (cubeFamily N) := fun p q h => by
  have h1 (i : Fin 4) := congrFun (congrArg Subtype.val h) i
  exact Prod.ext (FiniteSet.torusRep_injective (h1 1)) (Prod.ext (FiniteSet.torusRep_injective (h1 2)) (FiniteSet.torusRep_injective (h1 3)))

/-- The sum of the fourth cumulants over the torus. -/
private theorem tsum_cumulant :
    ∑' x : PinnedFamily Site 4, signedCumulant (torusFieldLaw N ε g lam R 0) x.1 =
      ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (torusCutLawTop N ε g lam R 0) ![0, v₂, v₃, v₄] := by
  simp only [← Fintype.sum_prod_type']
  rw [← tsum_fintype (L := .unconditional _), ← (cubeFamily_injective (N := N)).tsum_eq]
  · refine tsum_congr fun p => ?_
    rw [Limits.signedCumulant_torusFieldLaw fun j => by fin_cases j <;> first | exact cube_zero | exact cube_rep _]
    congr 1
    funext j
    fin_cases j
    · exact proj_zero
    · exact torusProj_torusRep p.1
    · exact torusProj_torusRep p.2.1
    · exact torusProj_torusRep p.2.2
  · intro x hx
    have h (j : Fin 4) : InTorusCube N (x.1 j) := by
      by_contra hc
      exact hx (Limits.signedCumulant_torusFieldLaw_of_notMem hc)
    refine ⟨(torusProj N (x.1 1), torusProj N (x.1 2), torusProj N (x.1 3)), Subtype.ext (funext fun j => ?_)⟩
    fin_cases j
    · exact (x.2 0 rfl).symm
    · exact h 1
    · exact h 2
    · exact h 3

/-- The bounds on a torus, with sums over `ℤ³`. -/
private theorem torus_bounds (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) :
    (∑' x, twoPoint (torusFieldLaw N ε g lam R 0) x) ^ 4 / 4 ≤
        (((3 * g)⁻¹).toReal + ∑' x, twoPoint (torusFieldLaw N ε g lam R 0) x ^ 2) *
          ∑' x : PinnedFamily Site 4, signedCumulant (torusFieldLaw N ε g lam R 0) x.1 ∧
      (((3 * g)⁻¹).toReal + ∑' x, twoPoint (torusFieldLaw N ε g lam R 0) x ^ 2) *
          ∑' x : PinnedFamily Site 4, signedCumulant (torusFieldLaw N ε g lam R 0) x.1 ≤
        12 * (∑' x, twoPoint (torusFieldLaw N ε g lam R 0) x) ^ 4 := by
  rw [tsum_twoPoint (fun t => t) rfl, tsum_twoPoint (fun t => t ^ 2) (by norm_num), tsum_cumulant]
  refine ferro_bounds hgb (((interactionIncreases ε hε lam).2.2 N).1 R hR) (fun u v => ⟨Equiv.addRight (v - u), ?_, fun a b => ?_⟩) 0
  · simp
  · simp only [torusCutInteraction, torusMatrix, Equiv.coe_addRight, add_sub_add_right_eq_sub, add_left_inj]

end Torus

end Bubble

open Bubble

/-- **Proposition 6.1, The coupling and the bubble** (`p.bubble`, line 1142). -/
theorem couplingBubble : Phi44Eps.CouplingBubble.Stmt := by
  intro ε hε0 hε1 g hg lam hlam R hR hχ
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, hε1⟩
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => neg_pos.2 (hlam h)⟩
  have hR' : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR
  have hχ' : chiTop ε g lam (ENNReal.ofReal R) < ⊤ := by rwa [chiTop_ofReal ε g lam hR]
  obtain ⟨hχ0, hV, -⟩ := runningCouplingPositive ε hε g lam R hgb hR hχ
  have hG := CubeSet.summable_twoPoint hε hgb hR hχ
  have hG2 : Summable fun x : Site => twoPoint (cutLaw ε g lam R 0) x ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_) (hG.mul_left (∑' x, twoPoint (cutLaw ε g lam R 0) x))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hG.le_tsum x fun y _ => CubeSet.twoPoint_cutLaw_nonneg hε hgb hR y) (CubeSet.twoPoint_cutLaw_nonneg hε hgb hR x)
  have e (x : PinnedFamily Site 4) : jointCumulant (cutLaw ε g lam R 0) (fun i φ => φ (x.1 i)) = -signedCumulant (cutLaw ε g lam R 0) x.1 := by
    simp only [signedCumulant, Fintype.card_fin, Nat.reduceDiv, Nat.reduceSub, pow_one, neg_one_mul, neg_neg]
  -- the limit along tori
  have hp : ParamsConverge (atTop : Filter ℕ) (fun _ => ε) (fun _ => g) (fun _ => lam) (fun _ => ENNReal.ofReal R) ε g lam (ENNReal.ofReal R) := by
    refine ⟨.of_forall fun _ => ⟨hε, hgb, hR'⟩, ⟨hε, hgb, hR'⟩, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, fun _ => tendsto_const_nhds, fun h => ?_⟩
    simp only [h, ite_true]
    exact tendsto_const_nhds
  have hN : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  obtain ⟨h1, h2⟩ := freeLawLimitsParameters ε g lam (ENNReal.ofReal R) hχ'
  obtain ⟨hex, -, -, h3⟩ := h1 ℕ atTop _ _ _ _ hp
  have hl1 := (h3 (fun n => n + 1) hN).2.2
  obtain ⟨c, hc, h4⟩ := h2 ENNReal.ofReal_lt_top 2 one_le_two
  have hl2 := (h4 ℕ atTop _ _ _ _ hp).2 (fun n => n + 1) hN
  have hD : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]
  rw [CutLawTopExists, hD] at hex
  rw [cutLawTop_ofReal ε g lam hR] at hl1 hl2
  have hl3 : Tendsto (fun n : ℕ => ∑' x : PinnedFamily Site 4, ENNReal.ofReal
      |signedCumulant (torusFieldLaw (n + 1) ε g lam (ENNReal.ofReal R) 0) x.1 - signedCumulant (cutLaw ε g lam R 0) x.1|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl2 (fun _ => zero_le) fun n => ENNReal.tsum_le_tsum fun x => ?_
    refine le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg hc.le ?_)))
    exact Real.iSup_nonneg fun i => norm_nonneg _
  have t1 := tendsto_tsum_of_l1 hG hl1
  have t2 := tendsto_tsum_of_l1 hG2 (tendsto_sq_of_l1 hG hl1)
  have t3 := tendsto_tsum_of_l1 hV hl3
  have b1 := le_of_tendsto_of_tendsto' ((t1.pow 4).div_const 4) ((t2.const_add _).mul t3) fun n => (torus_bounds (N := n + 1) hε hgb hR').1
  have b2 := le_of_tendsto_of_tendsto' ((t2.const_add _).mul t3) ((t1.pow 4).const_mul 12) fun n => (torus_bounds (N := n + 1) hε hgb hR').2
  -- the numbers of the statement
  have hχe : ∑' x, twoPoint (cutLaw ε g lam R 0) x = cutChi ε g lam R := by
    rw [cutChi, cutSusceptibility, susceptibility, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun x => (ENNReal.toReal_ofReal (CubeSet.twoPoint_cutLaw_nonneg hε hgb hR x)).symm
  rw [hχe] at b1 b2
  have hkey : R ^ (-ε) * runningCoupling ε g lam R * bubble ε g lam R =
      (((3 * g)⁻¹).toReal + ∑' x, twoPoint (cutLaw ε g lam R 0) x ^ 2) * (∑' x : PinnedFamily Site 4, signedCumulant (cutLaw ε g lam R 0) x.1) /
        (6 * cutChi ε g lam R ^ 4) := by
    have hRε : R ^ (-ε) * R ^ ε = 1 := by rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
    rw [runningCoupling, tsum_congr e, tsum_neg, neg_mul_neg, bubble, bubbleSum, ← mul_assoc, mul_div_assoc', hRε]
    ring
  have hχ4 : 0 < 6 * cutChi ε g lam R ^ 4 := by positivity
  refine ⟨hex, hG2, hV.neg.congr fun x => (e x).symm, ?_, ?_⟩
  · rw [hkey, le_div_iff₀ hχ4]
    linarith
  · rw [hkey, div_le_iff₀ hχ4]
    linarith

end Phi44Eps.Proofs
