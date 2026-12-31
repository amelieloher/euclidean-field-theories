module

public import SigmaModel.Statements.Count.Intrinsic
import SigmaModel.Proofs.Drift.FiniteSide.Alignment
import SigmaModel.Proofs.Drift.FiniteSide.Support
import SigmaModel.Proofs.Drift.MapFolding.Winding
import SigmaModel.Proofs.Tools.JetLe.Basic

/-! Aligned intrinsic volume, L6944 and L2664–L2676. -/

public section

namespace SigmaModel
namespace CountIntrinsicAligned

open DriftFiniteSide Filter
open scoped Topology

private theorem bareEnergy_const {G : Type} [AddCommGroup G] [Fintype G]
    {n : ℕ} (T : Periods G) (S : StepGeometry) (i : ℕ) (p : Sph n) :
    bareEnergy T S i (fun _ => p) = 0 := by
  simp [bareEnergy, Periods.diff, StepGeometry.apply, bondDiff, Periods.extend]

private theorem barePoly_const {G : Type} [AddCommGroup G] [Fintype G]
    {n : ℕ} (T : Periods G) (sym : Finset (Bool × Bool × Bool))
    (a : PolyCoef) (b : ℝ) (p : Sph n) :
    barePoly T sym a b (fun _ => p) = 0 := by
  have ht (o x : Site 0 0) : tangAt (fun _ => p) o x = 0 := by
    simp [tangAt, tang]
  unfold barePoly
  apply Finset.sum_eq_zero
  intro j hj
  have hm : 0 < j.2 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h | h | h <;> rw [h] <;> decide
  rw [show T.extend (fun _ => p) = (fun _ => p) from rfl]
  simp [polyTermOn, ht, unitSquare, zero_pow hm.ne']

open Classical in
private theorem small_term_zero {G : Type} [AddCommGroup G] {n M : ℕ}
    {T : Periods G} {u w δ ω : ℝ} {Y : BulkPart ℝ n}
    {F : TermFamily ℝ n G} {K : WeightFamily ℝ n G}
    (hF : F.IsRegular T 8 M u 64 δ) (hY : Y.IsRegular turnCodes 8 M u 64 δ ω)
    (hA : Y.Agrees T w F K) (hw : 4 ≤ w) (hT : T.Long w)
    {o : G} {P : Finset G} {E : Finset (EdgeOf G)}
    {Q : Finset Lattice} (hQ : IsSmallSet w Q) (hP : Q.image T.proj = P)
    {e v : Amb n} (h : IsFrame e v) :
    F o P E (fun _ => tilt h 0) = 0 := by
  classical
  by_contra hn
  have hs := hF.supp o P E (fun he => hn (by rw [he]; rfl))
  obtain ⟨Z, hZ, hZE⟩ := smallSupport_lift_graph hw hT hQ hP hs.2.1
  have ho : o ∈ Q.image T.proj := hP ▸ hs.2.1 hs.1
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
  have he := (hA Q Z hQ hZ (fun _ => tilt h 0)).1 x hx
  rw [hP, hZE] at he
  exact hn (he.trans (hY.affine x Q Z e v h).1)

private theorem aligned_anchor_bound {G : Type} [AddCommGroup G] [Fintype G]
    {n M : ℕ} {T : Periods G} {u w δ ω : ℝ} {Y : BulkPart ℝ n}
    {F : TermFamily ℝ n G} {K : WeightFamily ℝ n G}
    (hF : F.IsRegular T 8 M u 64 δ) (hY : Y.IsRegular turnCodes 8 M u 64 δ ω)
    (hA : Y.Agrees T w F K) (hw : 4 ≤ w) (hT : T.Long w) (hu : 0 < u)
    (o : G) {e v : Amb n} (h : IsFrame e v) :
    |∑ P, ∑ E, F o P E (fun _ => tilt h 0)| ≤ δ * Real.exp (-(4 * w / M)) := by
  classical
  obtain ⟨N, hN, hsum⟩ := hF.bound
  have hM : 0 < (M : ℝ) := by exact_mod_cast hF.scale_pos
  let c := Real.exp (-(4 * w / M))
  have hb (P : Finset G) (E : Finset (EdgeOf G)) :
      |F o P E (fun _ => tilt h 0)| ≤ N o P E :=
    Tools.jetLe_abs_le (hN o P E) hu (fun f _ => by simpa [Periods.diff] using hu.le)
  have ht (p : Finset G × Finset (EdgeOf G)) :
      |F o p.1 p.2 (fun _ => tilt h 0)| ≤ c * (Real.exp (64 * T.load M p.1) *
        N o p.1 p.2) := by
    have hn := (abs_nonneg _).trans (hb p.1 p.2)
    by_cases hs : ∃ Q : Finset Lattice, IsSmallSet w Q ∧ Q.image T.proj = p.1
    · obtain ⟨Q, hQ, hP⟩ := hs
      rw [small_term_zero hF hY hA hw hT hQ hP h, abs_zero]
      positivity
    have hp : p.1.Nonempty := by
      by_contra hn'
      have he := Finset.not_nonempty_iff_eq_empty.mp hn'
      exact hs ⟨∅, ⟨0, by simp⟩, by simp [he]⟩
    have hl := (SmallSupport.proof G T w M hF.scale_pos hT hw).1 p.1 hp hs
    have hr : 4 * w / M ≤ 64 * (T.load M p.1 : ℝ) := by
      rw [div_le_iff₀ hM]
      linarith only [hl]
    calc
      _ ≤ N o p.1 p.2 := hb _ _
      _ ≤ _ := by
        rw [show c * (Real.exp (64 * T.load M p.1) * N o p.1 p.2) =
            Real.exp (64 * T.load M p.1 - 4 * w / M) * N o p.1 p.2 by
          dsimp [c]
          rw [sub_eq_add_neg, Real.exp_add]
          ring]
        exact le_mul_of_one_le_left hn (Real.one_le_exp (sub_nonneg.mpr hr))
  rw [← Fintype.sum_prod_type (fun p : Finset G × Finset (EdgeOf G) =>
    F o p.1 p.2 (fun _ => tilt h 0))]
  calc
    _ ≤ ∑ p : Finset G × Finset (EdgeOf G), |F o p.1 p.2 (fun _ => tilt h 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Finset G × Finset (EdgeOf G),
        c * (Real.exp (64 * T.load M p.1) * N o p.1 p.2) :=
      Finset.sum_le_sum fun p _ => ht p
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hsum o Finset.univ) (Real.exp_pos _).le

private theorem aligned_read_bound {n w M : ℕ} [NeZero w]
    {S : StepGeometry} {i : ℕ} {a : PolyCoef} {b u δ ω : ℝ}
    {Y : BulkPart ℝ n} (hY : Y.IsRegular turnCodes 8 M u 64 δ ω)
    {f : Config (Site w w) n → ℝ} (hw : 4 ≤ (w : ℝ))
    (hf : (Periods.square w w).IsRegularDensity S i turnCodes b a Y 8 M u 64 δ ω w f)
    {e v : Amb n} (h : IsFrame e v) :
    |countAlignedValue h f - Y.vol| ≤ δ * Real.exp (-(4 * w / M)) := by
  classical
  let T := Periods.square w w
  obtain ⟨F, K, hF, _, hA, hg, hd⟩ := hf
  let q : Config (Site w w) n := fun _ => tilt h 0
  have hq (f : EdgeOf (Site w w)) : ‖T.diff q f‖ ≤ u := by
    simpa [T, q, Periods.diff] using hg.threshold.le
  have hlog := log_densityForm_of_short T S i turnCodes a b u Y.vol F K q
    hg.threshold.le hg.radius hq
  rw [← hd q, bareEnergy_const, barePoly_const] at hlog
  have hc : (Fintype.card (Site w w) : ℝ) = (w : ℝ) ^ 2 := by
    simp [Site, pow_two]
  rw [hc] at hlog
  have hw' : 0 < (w : ℝ)^2 := by positivity
  unfold countAlignedValue
  change |Real.log (f q) / (w : ℝ)^2 - Y.vol| ≤ _
  rw [show Real.log (f q) / (w : ℝ)^2 - Y.vol =
      -(∑ o, ∑ P, ∑ E, F o P E q) / (w : ℝ)^2 by
    apply (eq_div_iff hw'.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hw'.ne']
    linarith only [hlog]]
  rw [abs_div, abs_neg, abs_of_pos hw', div_le_iff₀ hw']
  calc
    _ ≤ ∑ o, |∑ P, ∑ E, F o P E q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Site w w, δ * Real.exp (-(4 * w / M)) :=
      Finset.sum_le_sum fun o _ =>
        aligned_anchor_bound hF hY hA hw (DriftMapFold.square_long w) hg.threshold o h
    _ = _ := by simp [pow_two, mul_comm]

end CountIntrinsicAligned

open CountIntrinsicAligned Filter in
open scoped Topology in
theorem CountIntrinsicAligned.proof : CountIntrinsicAligned.Stmt := by
  intro n hn Cl κ ε i hCl hκ hε a σ C ha M b u δ ω hM hb hu hδ hω Y hY f hf e v h
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  have hcast : Tendsto (fun w : ℕ => ((w + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hexp : Tendsto (fun w : ℕ => -(4 * (w + 3 : ℕ) / (M : ℝ))) atTop atBot := by
    simpa only [div_mul_eq_mul_div, neg_div, neg_mul] using
      hcast.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by norm_num : -(4 : ℝ) < 0) hm)
  have hlim : Tendsto (fun w : ℕ => δ * Real.exp (-(4 * (w + 3 : ℕ) / M))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hexp).const_mul δ
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [hf, eventually_ge_atTop 1] with w hw hge
  have hbound := aligned_read_bound hY (f := f w)
    (by exact_mod_cast (show 4 ≤ w + 3 by omega)) (by simpa using hw) h
  simpa using hbound

end SigmaModel
