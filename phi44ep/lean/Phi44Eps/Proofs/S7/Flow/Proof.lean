module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.Foundations.Kernels.Cut
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FiniteSet.Decay
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S7.Flow.Limit
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Flow.TwoPoint
import Phi44Eps.Proofs.S7.Flow.Uniform

/-!
# The flow: the equations of Proposition 7.1

Paper `paper/phi44eps.tex`, `p.flow`, line 1694, proof lines 1713–1745. At `(R₁, 0)` the norms of the cumulants are finite by Lemma 5.7(ii), and the first one is `χ_{R₁}`; hence they are finite at `(R₁, s₁)`
(`free_norm_ne_top`). All laws of the window have a weaker interaction, so the equation of the boxes passes to `ℤ³` (`free_hasDerivWithinAt`), for the path `s ↦ J_R + sQ` on `[0,s₁]` and for the path
`r ↦ J_r + sQ` on `[R/2,R₁]`, where `-r ∂_r D_r = α d_r K_r` is bounded.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace FlowEquations

/-! ### The norms at `s = 0` -/

section Norms

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

private theorem free_translate (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Site) (a : Site) :
    signedCumulant (freeState g b J 0) (fun i => x i + a) = signedCumulant (freeState g b J 0) x := by
  have h : (freeState g b J 0).map (fun φ x => φ (x + a)) = freeState g b J 0 :=
    (freeStateInvariant.1 g b J 0 hgb hJ le_rfl (freeStateLimit g b J hgb hJ).1).1 a
  have h1 := FreeLaws.signedCumulant_map (freeState g b J 0) (fun z : Site => z + a) x
  rw [h] at h1
  exact h1.symm

/-- By invariance the norm is the sum over the families with first point `0`. -/
private theorem free_norm_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {n m : ℕ} (hm : 2 * n = m + 1) :
    cumulantNorm (freeState g b J 0) m ≤ ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (signedCumulant (freeState g b J 0) x.1) := by
  let i₀ : Fin (2 * n) := ⟨0, by omega⟩
  rw [← pinnedSum_eq i₀ (by simp [hm])]
  refine iSup_le fun a => le_of_eq ?_
  let e : (Fin (2 * n) → Site) ≃ (Fin (2 * n) → Site) := Equiv.addRight fun _ => a
  rw [← e.tsum_eq]
  let S : Set (Fin (2 * n) → Site) := {x | ∀ i, i.val = 0 → x i = 0}
  have h := tsum_subtype S fun x => ENNReal.ofReal (signedCumulant (freeState g b J 0) x)
  refine Eq.trans (tsum_congr fun x => ?_) h.symm
  have h1 : signedCumulant (freeState g b J 0) (e x) = signedCumulant (freeState g b J 0) x := free_translate hgb hJ x a
  have h2 : e x i₀ = a ↔ x ∈ S := by
    have h3 : e x i₀ = x i₀ + a := rfl
    rw [h3, add_eq_right]
    refine ⟨fun h i hi => ?_, fun h => h i₀ rfl⟩
    rw [show i = i₀ from Fin.ext hi]
    exact h
  rw [h1]
  by_cases hx : x ∈ S
  · rw [ite_eq_left (h2.2 hx), Set.indicator_of_mem hx]
  · rw [ite_eq_right (mt h2.1 hx), Set.indicator_of_notMem hx]

private theorem familyNorm_nonneg {m : ℕ} (x : Fin m → Site) : 0 ≤ familyNorm x := Real.iSup_nonneg fun _ => norm_nonneg _

private theorem cut_norm_ne_top {ε lam R : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R)
    (hJ : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R))) (hχ : cutSusceptibility ε g lam R < ⊤) {m : ℕ} (hm : Odd m) :
    cumulantNorm (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R)) 0) m ≠ ⊤ := by
  obtain ⟨k, hk⟩ := hm
  obtain ⟨c, hc, C, h⟩ := finiteSetTestDecay R (cutSusceptibility ε g lam R).toReal (k + 1) (by omega)
  have h1 := (h ε hε g lam R hgb hR le_rfl (ENNReal.ofReal_toReal hχ.ne).ge).2.1
  refine (((free_norm_le hgb hJ (n := k + 1) (by omega)).trans (ENNReal.tsum_le_tsum fun x => ?_)).trans h1).trans_lt ENNReal.ofReal_lt_top |>.ne
  refine le_mul_of_one_le_right' ?_
  rw [ENNReal.one_le_ofReal]
  exact Real.one_le_exp (mul_nonneg hc.le (familyNorm_nonneg _))

private theorem cut_norm_one_le {ε lam R : ℝ} (hgb : IsFerroParam g (-lam)) (hJ : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R))) :
    cumulantNorm (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R)) 0) 1 ≤ cutSusceptibility ε g lam R := by
  rw [cumulantNorm_one (free_pair hgb hJ)]
  refine iSup_le fun a => le_of_eq ?_
  simp only [Sources.pairMoment_freeState_eq hgb hJ]
  exact (Equiv.subRight a).tsum_eq fun z => ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) z)

end Norms

/-! ### The kernels -/

section Kernels

variable {ε : ℝ}

private theorem interactionKernel_inserted (ε lam R s : ℝ) (Q : Site → ℝ) :
    interactionKernel ε lam (insertedCutoff ε R s Q) = fun z => interactionKernel ε lam (cutKernel ε R) z + s * Q z := by
  funext z
  simp only [interactionKernel, insertedCutoff]
  ring

private theorem isInteractionKernel_cutKernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ} (hR : 0 < R) :
    IsInteractionKernel (interactionKernel ε lam (cutKernel ε R)) := by
  have h := ((interactionIncreases ε hε lam).1 _ (ENNReal.ofReal_pos.2 hR)).1
  simpa [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hR.le] using h

private theorem interactionKernel_mono (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R R' : ℝ} (hR : 0 < R) (h : R ≤ R') (z : Site) :
    interactionKernel ε lam (cutKernel ε R) z ≤ interactionKernel ε lam (cutKernel ε R') z := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have h1 := (interactionIncreases ε hε lam).2.1 _ _ (ENNReal.ofReal_pos.2 hR) ((ENNReal.ofReal_lt_ofReal_iff (hR.trans h)).2 h) z
  simpa [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (hR.trans h).le] using h1.le

private theorem hasDerivAt_interactionKernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {r : ℝ} (hr : 0 < r) (z : Site) :
    HasDerivAt (fun r => interactionKernel ε lam (cutKernel ε r) z) (r⁻¹ * flowKernel ε r z) r := by
  have h := ((cutKernelMass ε hε.1 (by linarith [hε.2]) r hr).2.2 z).const_add (kineticKernel ε z + if z = 0 then lam else 0)
  have h2 : r⁻¹ * flowKernel ε r z = -(-(alphaExp ε * cutMass ε r * smoothingKernel r z) / r) := by
    simp only [flowKernel]
    ring
  rw [h2]
  exact h.neg

private theorem gamma_pos (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : 0 < Real.Gamma (1 - alphaExp ε / 2) :=
  Real.Gamma_pos_of_pos (by unfold alphaExp; linarith [hε.2])

private theorem alpha_pos (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : 0 < alphaExp ε := by
  unfold alphaExp
  linarith [hε.1]

private theorem flowKernel_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {r : ℝ} (hr : 0 < r) (z : Site) : 0 ≤ flowKernel ε r z :=
  mul_nonneg (mul_nonneg (alpha_pos hε).le (div_nonneg (Real.rpow_nonneg hr.le _) (gamma_pos hε).le)) (Kernels.heatKernel_nonneg (sq_nonneg r) z)

private theorem flowKernel_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (z : Site) :
    r⁻¹ * flowKernel ε r z ≤ r₀⁻¹ * (alphaExp ε * cutMass ε r₀) := by
  have h0 : 0 < r := hr₀.trans_le hr
  have h1 : cutMass ε r ≤ cutMass ε r₀ :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr₀ hr (neg_nonpos.2 (alpha_pos hε).le)) (gamma_pos hε).le
  have h2 : 0 ≤ cutMass ε r := div_nonneg (Real.rpow_nonneg h0.le _) (gamma_pos hε).le
  refine mul_le_mul (inv_anti₀ hr₀ hr) ?_ (flowKernel_nonneg hε h0 z) (inv_nonneg.2 hr₀.le)
  exact (mul_le_of_le_one_right (mul_nonneg (alpha_pos hε).le h2) (Kernels.heatKernel_le_one (sq_nonneg r) z)).trans
    (mul_le_mul_of_nonneg_left h1 (alpha_pos hε).le)

private theorem continuousOn_flowKernel (ε : ℝ) (z : Site) : ContinuousOn (fun r => r⁻¹ * flowKernel ε r z) (Set.Ioi 0) := by
  have h1 : ContinuousOn (fun r : ℝ => r ^ (-alphaExp ε)) (Set.Ioi 0) := fun r hr =>
    (Real.continuousAt_rpow_const r _ (Or.inl (ne_of_gt hr))).continuousWithinAt
  have h2 : Continuous fun r => smoothingKernel r z := (Kernels.continuous_heatKernel z).comp (continuous_pow 2)
  exact (continuousOn_inv₀.mono fun r hr => ne_of_gt hr).mul ((continuousOn_const.mul (h1.div_const _)).mul h2.continuousOn)

private theorem insertionDeriv_mul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (q : Site → ℝ) (μ : Measure Field) (x : ι → Site) :
    insertionDeriv (fun a d => c * q (a - d)) μ x = c * insertionDeriv (fun a d => q (a - d)) μ x := by
  simp only [insertionDeriv, mul_assoc c, tsum_mul_left]
  ring

end Kernels

end FlowEquations

open FlowEquations

/-- **Proposition 7.1, The flow** (`p.flow`, line 1694), the equations. -/
theorem flowEquationInsertion : Phi44Eps.FlowEquation.partInsertion.Stmt := by
  intro ε g lam Q R₁ s₁ ⟨⟨hε0, hε1, hgb⟩, ⟨hQ0, hQe, hQs⟩, hR₁, hχ, hs₁, hwin⟩ R hR s hs
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0, by linarith⟩
  have hJ₁ := isInteractionKernel_cutKernel hε lam hR₁
  -- the norms at `(R₁, s₁)`
  have hθ : cumulantNorm (freeState g (-lam) (interactionKernel ε lam (cutKernel ε R₁)) 0) 1 * (ENNReal.ofReal s₁ * ∑' z, ENNReal.ofReal (Q z)) < 1 := by
    refine (mul_le_mul_left (cut_norm_one_le hgb hJ₁) _).trans_lt ?_
    rw [← ENNReal.ofReal_toReal hχ.ne, ← ENNReal.ofReal_tsum_of_nonneg hQ0 hQs, ← ENNReal.ofReal_mul hs₁, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_lt_one]
    calc _ = s₁ * cutChi ε g lam R₁ * ∑' x, Q x := by
          rw [cutChi]
          ring
      _ < 1 := hwin
  have hK := isInteractionKernel_add hJ₁ hQ0 hQe hQs hs₁
  have hfin (m : ℕ) (hm : Odd m) := free_norm_ne_top hgb hJ₁ hQ0 hQe hQs hs₁ (fun m hm => cut_norm_ne_top hε hgb hR₁ hJ₁ hχ hm) hθ hm
  have hJ {r t : ℝ} (hr : r ∈ Set.Ioc 0 R₁) (ht : t ∈ Set.Icc 0 s₁) := isInteractionKernel_add (isInteractionKernel_cutKernel hε lam hr.1) hQ0 hQe hQs ht.1
  have hle {r t : ℝ} (hr : r ∈ Set.Ioc 0 R₁) (ht : t ∈ Set.Icc 0 s₁) (z : Site) :
      interactionKernel ε lam (cutKernel ε r) z + t * Q z ≤ interactionKernel ε lam (cutKernel ε R₁) z + s₁ * Q z :=
    add_le_add (interactionKernel_mono hε lam hr.1 hr.2 z) (mul_le_mul_of_nonneg_right ht.2 (hQ0 z))
  simp only [LatticeLawExists, insertedLaw, latticeLaw, interactionKernel_inserted]
  refine ⟨(freeStateLimit g (-lam) _ hgb (hJ hR hs)).1, fun n hn x => ?_⟩
  have h2 : Even (Fintype.card (Fin (2 * n))) := by simp
  have h0 : 0 < Fintype.card (Fin (2 * n)) := by simp; omega
  refine ⟨free_nonneg hgb (hJ hR hs) h2 h0 x, ?_, ?_⟩
  · -- the path `t ↦ J_R + tQ`
    exact free_hasDerivWithinAt hgb (J := fun t z => interactionKernel ε lam (cutKernel ε R) z + t * Q z) (q := fun _ => Q) (C := ∑' z, Q z)
      (fun t ht => hJ hR ht) (fun t _ z => by simpa using ((hasDerivAt_id t).mul_const (Q z)).const_add (interactionKernel ε lam (cutKernel ε R) z))
      (fun _ _ => hQ0) (fun _ _ z => hQs.le_tsum z fun y _ => hQ0 y) (fun _ => continuousOn_const) hK (fun t ht => hle hR ht) hfin h2 h0 x hs
  · -- the path `r ↦ J_r + sQ`
    have hR2 : 0 < R / 2 := half_pos hR.1
    have hsub {r : ℝ} (hr : r ∈ Set.Icc (R / 2) R₁) : r ∈ Set.Ioc 0 R₁ := ⟨hR2.trans_le hr.1, hr.2⟩
    have h := free_hasDerivWithinAt hgb (J := fun r z => interactionKernel ε lam (cutKernel ε r) z + s * Q z) (q := fun r z => r⁻¹ * flowKernel ε r z)
      (u := R / 2) (v := R₁) (fun r hr => hJ (hsub hr) hs) (fun r hr z => (hasDerivAt_interactionKernel hε lam (hsub hr).1 z).add_const (s * Q z))
      (fun r hr z => mul_nonneg (inv_nonneg.2 (hsub hr).1.le) (flowKernel_nonneg hε (hsub hr).1 z)) (fun r hr z => flowKernel_le hε hR2 hr.1 z)
      (fun z => (continuousOn_flowKernel ε z).mono fun r hr => (hsub hr).1) hK (fun r hr => hle (hsub hr) hs) hfin h2 h0 x
      (t := R) ⟨half_le_self hR.1.le, hR.2⟩
    rw [insertionDeriv_mul] at h
    refine h.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hR.1))] with r hr hr2
    exact ⟨le_of_lt hr2, hr.2⟩

end Phi44Eps.Proofs
