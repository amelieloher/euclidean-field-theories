module

public import Phi44Eps.Statements.S5.KernelStatements
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Interaction.Pointwise
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Continuity of `J_R` in `ℓ¹`

The target is `interactionContinuous` (`paper/phi44eps.tex`, line 1043). Every entry converges (`Pointwise.lean`), and off the origin
`0 ≤ J_R(x) ≤ -A_ε(x) ≤ C|x|^{-3-α} ≤ C|x|^{-9/2} ≤ (C/c)(-A₀(x))` with the summable kernel `A₀` of `ε = 0`: dominated convergence for sums. On a torus of side `N` the difference
of the two matrices is, entry by entry, the sum over the periodic images of `J_{R_i} - 1_{cube} J_R`, and every site is in the cube for large `N`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Interaction

/-- One summable bound for all interactions, off the origin. -/
private theorem exists_dominating : ∃ b : Site → ℝ, Summable b ∧ (∀ x, 0 ≤ b x) ∧
    ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ R : ℝ≥0∞, 0 < R → ∀ x : Site, x ≠ 0 → |cutInteraction ε 0 R x| ≤ b x := by
  obtain ⟨c, hc, C, hC⟩ := kineticKernelBounds
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨le_rfl, by norm_num⟩
  refine ⟨fun x => |C| / c * |kineticKernel 0 x|, (kernelRowSums 0 h0).1.summable.abs.mul_left _, fun x => by positivity, fun ε hε R hR x hx => ?_⟩
  obtain ⟨-, hup, -⟩ := (hC ε hε).1 x hx
  obtain ⟨hlow, -⟩ := (hC 0 h0).1 x hx
  have hn : 1 ≤ siteNorm x := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    refine le_trans ?_ (KernelBounds.abs_coord_le_siteNorm x k)
    exact_mod_cast Int.one_le_abs hk
  have hexp : siteNorm x ^ (-3 - alphaExp ε) ≤ siteNorm x ^ (-3 - alphaExp 0) :=
    Real.rpow_le_rpow_of_exponent_le hn (by unfold alphaExp; linarith [hε.1])
  have hp : 0 ≤ siteNorm x ^ (-3 - alphaExp ε) := Real.rpow_nonneg (by linarith) _
  have hJ : cutInteraction ε 0 R x ≤ -kineticKernel ε x := by
    rw [cutInteraction, interactionKernel_of_ne hx]
    linarith [cutKernelTop_nonneg hε hR x]
  rw [abs_of_pos (cutInteraction_pos hε 0 hR hx)]
  calc cutInteraction ε 0 R x ≤ C * siteNorm x ^ (-3 - alphaExp ε) := hJ.trans hup
    _ ≤ |C| * siteNorm x ^ (-3 - alphaExp 0) := mul_le_mul (le_abs_self C) hexp hp (abs_nonneg C)
    _ = |C| / c * (c * siteNorm x ^ (-3 - alphaExp 0)) := by field_simp
    _ ≤ |C| / c * |kineticKernel 0 x| := by
        gcongr
        exact hlow.trans (neg_le_abs _)

/-- Dominated convergence for sums over `ℤ³`, with a bound off the origin only. -/
private theorem tendsto_tsum_abs_sub {ι : Type} {l : Filter ι} {G F : ι → Site → ℝ} {J b : Site → ℝ} (hb : Summable b) (hb0 : ∀ x, 0 ≤ b x)
    (hJ : ∀ x, x ≠ 0 → |J x| ≤ b x) (hG : ∀ᶠ i in l, ∀ x, x ≠ 0 → |G i x| ≤ b x) (hpt : ∀ x, Tendsto (fun i => G i x) l (𝓝 (J x)))
    (hF : ∀ i x, |F i x| ≤ |J x|) (hlim : ∀ x, ∀ᶠ i in l, F i x = J x) : Tendsto (fun i => ∑' x, |G i x - F i x|) l (𝓝 0) := by
  have hsum : Summable fun x : Site => 2 * b x + if x = 0 then 2 * |J 0| + 1 else 0 :=
    (hb.mul_left 2).add (hasSum_ite_eq (0 : Site) (2 * |J 0| + 1)).summable
  have hz : Tendsto (fun i => ∑' x, |G i x - F i x|) l (𝓝 (∑' _ : Site, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun x => ?_) ?_
    · have h1 := ((hpt x).sub_const (J x)).abs
      rw [sub_self, abs_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hlim x] with i hi
      rw [hi]
    · filter_upwards [hG, (hpt 0).abs.eventually (gt_mem_nhds (lt_add_one |J 0|))] with i hi hzi x
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have ht := abs_sub (G i x) (F i x)
      have hFx := hF i x
      by_cases hx : x = 0
      · subst hx
        simp only [ite_true]
        linarith only [hb0 0, ht, hFx, hzi]
      · simp only [hx, ite_false]
        linarith only [hi x hx, hJ x hx, ht, hFx]
  rwa [tsum_zero] at hz

/-- Continuity on `[0, 1/5] × (0,∞]` in terms of convergent parameters. -/
private theorem tendsto_of_continuousOn {ι : Type} {l : Filter ι} {εs : ι → ℝ} {Rs : ι → ℝ≥0∞} {ε : ℝ} {R : ℝ≥0∞} {f : ℝ → ℝ≥0∞ → ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ≥0∞ => f q.1 q.2) (Set.Icc (0 : ℝ) (1 / 5) ×ˢ Set.Ioi 0))
    (hev : ∀ᶠ i in l, εs i ∈ Set.Icc (0 : ℝ) (1 / 5) ∧ 0 < Rs i) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (hεs : Tendsto εs l (𝓝 ε))
    (hRs : Tendsto Rs l (𝓝 R)) : Tendsto (fun i => f (εs i) (Rs i)) l (𝓝 (f ε R)) := by
  have hq : Tendsto (fun i => (εs i, Rs i)) l (𝓝[Set.Icc (0 : ℝ) (1 / 5) ×ˢ Set.Ioi 0] (ε, R)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hεs.prodMk_nhds hRs, ?_⟩
    filter_upwards [hev] with i hi
    exact Set.mk_mem_prod hi.1 hi.2
  exact Tendsto.comp (hf (ε, R) (Set.mk_mem_prod hε hR)) hq

/-- The kernels converge in `ℓ¹`, also when the limit is cut off by sets that increase to `ℤ³`. -/
private theorem tendsto_tsum_abs {ι : Type} {l : Filter ι} {εs : ι → ℝ} {Rs : ι → ℝ≥0∞} {ε : ℝ} {R : ℝ≥0∞}
    (hev : ∀ᶠ i in l, εs i ∈ Set.Icc (0 : ℝ) (1 / 5) ∧ 0 < Rs i) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (hεs : Tendsto εs l (𝓝 ε))
    (hRs : Tendsto Rs l (𝓝 R)) {F : ι → Site → ℝ} (hF : ∀ i x, |F i x| ≤ |cutInteraction ε 0 R x|) (hlim : ∀ x, ∀ᶠ i in l, F i x = cutInteraction ε 0 R x) :
    Tendsto (fun i => ∑' x, |cutInteraction (εs i) 0 (Rs i) x - F i x|) l (𝓝 0) := by
  obtain ⟨b, hb, hb0, hdom⟩ := exists_dominating
  have h1 : ∀ x, x ≠ 0 → |cutInteraction ε 0 R x| ≤ b x := hdom ε hε R hR
  have h2 : ∀ᶠ i in l, ∀ x, x ≠ 0 → |cutInteraction (εs i) 0 (Rs i) x| ≤ b x := by
    filter_upwards [hev] with i hi
    exact hdom _ hi.1 _ hi.2
  have h3 (x : Site) : Tendsto (fun i => cutInteraction (εs i) 0 (Rs i) x) l (𝓝 (cutInteraction ε 0 R x)) :=
    tendsto_of_continuousOn (f := fun e r => cutInteraction e 0 r x) (continuousOn_cutInteraction x) hev hε hR hεs hRs
  exact tendsto_tsum_abs_sub hb hb0 h1 h2 h3 hF hlim

/-! ### The cube of a torus -/

/-- Every site is in the cube of all large tori. -/
private theorem torusRep_torusProj {N : ℕ} {x : Site} (h : 2 * siteOneNorm x < N) : torusRep (torusProj N x) = x := by
  have hN : NeZero N := ⟨by omega⟩
  funext k
  have hk : (x k).natAbs ≤ siteOneNorm x := Finset.single_le_sum (f := fun k => (x k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hs : (-(torusProj N x k)).valMinAbs = -x k := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨by simp [torusProj], ?_, ?_⟩ <;> omega
  rw [torusRep, hs, neg_neg]

/-- The distance of the kernel on the torus to the restriction of a kernel on `ℤ³` is at most a distance on `ℤ³`. -/
private theorem sum_torus_le (N : ℕ) [NeZero N] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R : ℝ≥0∞} (hR : 0 < R) {J : Site → ℝ} (hJ : Summable J) :
    ∑ x : TorusSite N, |torusCutInteraction N ε 0 R x 0 - J (torusRep x)| ≤
      ∑' z : Site, |cutInteraction ε 0 R z - if torusRep (torusProj N z) = z then J z else 0| := by
  have hF : Summable fun z : Site => |cutInteraction ε 0 R z - if torusRep (torusProj N z) = z then J z else 0| := by
    refine ((summable_cutInteraction hε 0 hR).sub (Summable.of_norm_bounded hJ.abs fun z => ?_)).abs
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact abs_nonneg _
  have hfib (x : TorusSite N) : Summable fun z : Site => if torusProj N z = x then
      |cutInteraction ε 0 R z - if torusRep (torusProj N z) = z then J z else 0| else 0 :=
    hF.of_nonneg_of_le (fun z => by split_ifs <;> positivity) fun z => by split_ifs <;> first | exact le_rfl | positivity
  rw [(Periodisation.hasSum_of_fibres N fun x => (hfib x).hasSum).tsum_eq]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 := hasSum_torusCutInteraction N hε 0 hR x 0
  simp only [sub_zero, ite_self, add_zero] at h1
  have h2 := (h1.sub (hasSum_ite_eq (torusRep x) (J (torusRep x)))).congr_fun
    (g := fun z : Site => if torusProj N z = x then cutInteraction ε 0 R z - (if torusRep (torusProj N z) = z then J z else 0) else 0) fun z => by
      by_cases hz : torusProj N z = x
      · simp only [hz, ite_true]
        by_cases hr : z = torusRep x
        · subst hr; simp
        · simp [hr, Ne.symm hr]
      · have hr : z ≠ torusRep x := fun h => hz (h ▸ torusProj_torusRep x)
        simp [hz, hr]
  rw [← h2.tsum_eq]
  have hnorm (z : Site) : ‖if torusProj N z = x then cutInteraction ε 0 R z - (if torusRep (torusProj N z) = z then J z else 0) else 0‖ =
      if torusProj N z = x then |cutInteraction ε 0 R z - if torusRep (torusProj N z) = z then J z else 0| else 0 := by
    by_cases hz : torusProj N z = x
    · simp only [hz, ite_true, Real.norm_eq_abs]
    · simp only [hz, ite_false, norm_zero]
  refine (norm_tsum_le_tsum_norm ((hfib x).congr fun z => (hnorm z).symm)).trans (le_of_eq (tsum_congr hnorm))

end Interaction

open Interaction

/-- **Continuity of the interaction in the parameters** (`Phi44Eps.InteractionContinuous.Stmt`, line 1043). -/
theorem interactionContinuous : Phi44Eps.InteractionContinuous.Stmt := by
  intro ι l εs Rs ε R hev hR hεs hRs
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨tendsto_bot, fun _ _ _ => tendsto_bot⟩
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := isClosed_Icc.mem_of_tendsto hεs (hev.mono fun i hi => hi.1)
  have hJ := summable_cutInteraction hε 0 hR
  constructor
  · have h := ENNReal.tendsto_ofReal (tendsto_tsum_abs hev hε hR hεs hRs (F := fun _ => cutInteraction ε 0 R) (fun _ _ => le_rfl)
      fun _ => .of_forall fun _ => rfl)
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards [hev] with i hi
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) ((summable_cutInteraction hi.1 0 hi.2).sub hJ).abs
  · intro Ns _ hNs
    have h := tendsto_tsum_abs hev hε hR hεs hRs (F := fun i z => if torusRep (torusProj (Ns i) z) = z then cutInteraction ε 0 R z else 0)
      (fun i x => by split_ifs <;> simp) fun x => by
        filter_upwards [hNs.eventually_gt_atTop (2 * siteOneNorm x)] with i hi
        rw [torusRep_torusProj hi]
        simp
    refine squeeze_zero' (.of_forall fun i => Finset.sum_nonneg fun x _ => abs_nonneg _) ?_ h
    filter_upwards [hev] with i hi
    exact sum_torus_le (Ns i) hi.1 hi.2 hJ

end Phi44Eps.Proofs
