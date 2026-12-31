module

public import SigmaModel.Proofs.Spin.Rough.Clip
public import SigmaModel.Proofs.Loc.Near.SmoothExponent
import SigmaModel.Proofs.Loc.Near.WordAlgebra
import SigmaModel.Proofs.Loc.SiteSums.Geometry
import Mathlib.Tactic.Linarith

/-!
# Smooth truncation for `SpinRoughAction`

L3267–L3274. The selected terms agree with the frozen action along the tested rotation.
The omitted terms carry an exponential load weight.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.SpinRough

open LocNear LocScore

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

open Classical in
@[expose] noncomputable def clippedSmooth (F : TermFamily ℝ n G) (M : ℕ) (u R : ℝ)
    (q : Config G n) : ℝ :=
  ∑ o, ∑ P, ∑ X, if (T.load M P : ℝ) ≤ R then F o P X q * torusMask T u X q else 0

theorem cont_clippedSmooth {M : ℕ} {u δ R : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    {F : TermFamily ℝ n G} (hF : F.IsRegular T 8 M u 64 δ) :
    Continuous (clippedSmooth T F M u R) := by
  classical
  unfold clippedSmooth
  refine continuous_finsetSum _ fun o _ => continuous_finsetSum _ fun P _ =>
    continuous_finsetSum _ fun X _ => ?_
  split_ifs
  · exact clip_continuous T hu hu' hF o P X
  · exact continuous_const

omit [Fintype G] in
private theorem load_distance {M : ℕ} (hM : 1 ≤ M) {P : Finset G} {x y : G}
    (hx : x ∈ P) (hy : y ∈ P) :
    T.graphDist x y ≤ 3 * (M * T.load M P) := by
  exact LocSiteSums.graphDist_le_of_load T (ObsLoads.load_eligible (T := T) hM P).1 rfl hx hy

omit [Fintype G] in
private theorem clip_eq_constant {u : ℝ} {F : TermFamily ℝ n G} {M : ℕ} {δ : ℝ}
    (hF : F.IsRegular T 8 M u 64 δ) (o : G) (P : Finset G) (X : Finset (EdgeOf G))
    (x : G) {O : Amb n →L[ℝ] Amb n} (hO : Bg.SpinSkew O)
    (q : Config G n) (hx : x ∉ T.sites X) (t : ℝ) :
    F o P X (siteCurve x O q t) * torusMask T u X (siteCurve x O q t) =
      F o P X q * torusMask T u X q := by
  classical
  have h (y : G) (hy : y ∈ T.sites X) : siteCurve x O q t y = q y := by
    apply Subtype.ext
    have hne : y ≠ x := fun he => hx (by simpa only [he] using hy)
    rw [siteCurve_apply x hO, ite_eq_right hne]
  rw [hF.isLocal o P X h]
  congr 1
  refine Finset.prod_congr rfl fun e he => ?_
  have hb : e.1 ∈ T.sites X := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)
  have ht : T.tip e ∈ T.sites X := Finset.mem_union_right _ (Finset.mem_image_of_mem T.tip he)
  simp [Periods.diff, h _ hb, h _ ht]

/-- Crude bound in terms of the size of a graph ball enclosing each retained support. -/
theorem clipped_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
      (T : Periods G) {M : ℕ} {u δ R : ℝ} (_hu : 0 < u) (_hu' : u ≤ 1)
      {F : TermFamily ℝ n G} (_hF : F.IsRegular T 8 M u 64 δ)
      (r : ℕ) (_hr : ∀ P : Finset G, (T.load M P : ℝ) ≤ R → 3 * (M * T.load M P) ≤ r)
      (q : Config G n) (x : G) (O : Amb n →L[ℝ] Amb n) (_hO : Bg.SpinSkew O) (_hO₁ : ‖O‖ ≤ 1),
      ∃ d : ℝ, HasDerivAt (fun t => clippedSmooth T F M u R (siteCurve x O q t)) d 0 ∧
        |d| ≤ C * ((2 * (r : ℝ) + 1) ^ 2) *
          (1 + 2 * (2 * (r : ℝ) + 1) ^ 2) * δ / u := by
  classical
  obtain ⟨C, hC, hterm⟩ := clipped_term_deriv
  refine ⟨C, hC, ?_⟩
  intro G _ _ n T M u δ R hu hu' F hF r hr q x O hO hO₁
  obtain ⟨N, hN, hsum⟩ := hF.bound
  have hN₀ (o P X) : 0 ≤ N o P X := jet_nonneg T o X _ (fun _ => q x) hu.le
    (fun e _ => by simp [Periods.diff, show 0 < 4 * u by positivity]) (hN o P X)
  let S := (Finset.univ : Finset G).filter fun y => T.graphDist x y ≤ r
  let C' := C * (1 + 2 * (2 * (r : ℝ) + 1) ^ 2) / u
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hd (o P X) :
      ∃ d, HasDerivAt (fun t => if (T.load M P : ℝ) ≤ R then
        F o P X (siteCurve x O q t) * torusMask T u X (siteCurve x O q t) else 0) d 0 ∧
        |d| ≤ if o ∈ S then C' * N o P X else 0 := by
    have hz : 0 ≤ if o ∈ S then C' * N o P X else 0 := by
      split
      · exact mul_nonneg hC' (hN₀ o P X)
      · exact le_rfl
    by_cases hR : (T.load M P : ℝ) ≤ R
    · simp only [hR, ite_true]
      by_cases hF₀ : F o P X = 0
      · refine ⟨0, ?_, by simpa using hz⟩
        simpa [hF₀] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      by_cases hx : x ∈ T.sites X
      · obtain ⟨ho, hX, _⟩ := hF.supp o P X hF₀
        have hxp := hX hx
        have hoS : o ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (load_distance T hF.scale_pos hxp (hX ho)).trans (hr P hR)⟩
        have hX₁ : X ⊆ S ×ˢ (Finset.univ : Finset (Fin 2)) := by
          intro e he
          have hep := hX (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (load_distance T hF.scale_pos hxp hep).trans (hr P hR)⟩, Finset.mem_univ _⟩
        have hcard : X.card ≤ (2 * r + 1) ^ 2 * 2 := by
          refine (Finset.card_le_card hX₁).trans ?_
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_right 2 (LocSiteSums.graphBall_card T x r)
        have hcard' : (X.card : ℝ) ≤ 2 * (2 * (r : ℝ) + 1) ^ 2 := by
          rw [mul_comm (2 : ℝ)]
          exact_mod_cast hcard
        obtain ⟨d, hd, hdb⟩ := hterm T hu hu' hF o P X _ (hN o P X) q x O hO hO₁
        refine ⟨d, hd, hdb.trans ?_⟩
        rw [ite_eq_left hoS]
        dsimp [C']
        calc
          _ ≤ C * N o P X * (1 + 2 * (2 * (r : ℝ) + 1) ^ 2) / u :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcard')
              (mul_nonneg hC.le (hN₀ o P X))) hu.le
          _ = _ := by ring
      · refine ⟨0, ?_, by simpa using hz⟩
        simpa only [clip_eq_constant T hF o P X x hO q hx] using
          (hasDerivAt_const (0 : ℝ) (F o P X q * torusMask T u X q))
    · exact ⟨0, by simpa [hR] using hasDerivAt_const (0 : ℝ) (0 : ℝ), by simpa using hz⟩
  choose d hd hdb using hd
  have hδ : 0 ≤ δ := by simpa using hsum x ∅
  refine ⟨∑ o, ∑ P, ∑ X, d o P X, ?_, ?_⟩
  · exact HasDerivAt.fun_sum fun o _ => HasDerivAt.fun_sum fun P _ =>
      HasDerivAt.fun_sum fun X _ => hd o P X
  · have hanchor (o : G) : (∑ P, ∑ X, N o P X) ≤ δ := by
      rw [← Fintype.sum_prod_type (fun p : Finset G × Finset (EdgeOf G) => N o p.1 p.2)]
      refine (Finset.sum_le_sum fun p _ => ?_).trans (hsum o Finset.univ)
      exact le_mul_of_one_le_left (hN₀ o p.1 p.2) (Real.one_le_exp (by positivity))
    calc
      _ ≤ ∑ o : G, ∑ P : Finset G, ∑ X : Finset (EdgeOf G),
          if o ∈ S then C' * N o P X else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => hdb o P X)
      _ ≤ ∑ o : G, if o ∈ S then C' * δ else 0 := by
        apply Finset.sum_le_sum
        intro o _
        split_ifs with ho
        · simp only [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hanchor o) hC'
        · simp
      _ ≤ C * ((2 * (r : ℝ) + 1) ^ 2) * (1 + 2 * (2 * (r : ℝ) + 1) ^ 2) * δ / u := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        have hs : (S.card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ 2 := by
          exact_mod_cast LocSiteSums.graphBall_card T x r
        refine (mul_le_mul_of_nonneg_right hs (mul_nonneg hC' hδ)).trans_eq ?_
        dsimp [C']
        ring

theorem frozen_along {M : ℕ} {u δ : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) {F : TermFamily ℝ n G} (hF : F.IsRegular T 8 M u 64 δ)
    (keep : Finset G → Prop) (q : Config G n) (x : G) (O : Amb n →L[ℝ] Amb n)
    (hO : Bg.SpinSkew O) (hO₁ : ‖O‖ ≤ 1) :
    DifferentiableAt ℝ (fun t => frozenSmooth T F u keep q (siteCurve x O q t)) 0 := by
  obtain ⟨f, hf, he⟩ := frozen_smooth_ambient T F hF hu hu' keep q q
    (fun X hX e he => (hX e he).trans_lt (by linarith))
  obtain ⟨_, _, hd⟩ := ambientCurve_deriv q x hO hO₁
  have hf' := hf.differentiableAt (by norm_num)
  rw [← siteCurve_zero x hO q] at hf'
  simpa only [Function.comp_def, he] using hf'.comp 0 hd.differentiableAt

theorem smooth_score_compare :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
      (T : Periods G) {M : ℕ} {u δ R rad D : ℝ} (_hu : 0 < u) (_hu' : u ≤ 1)
      {F : TermFamily ℝ n G} (_hF : F.IsRegular T 8 M u 64 δ)
      (_hcut : 3 * (M : ℝ) * R ≤ rad) (_hdist : 3 * (M : ℝ) * R ≤ D)
      (q : Config G n) (x : G) (O : Amb n →L[ℝ] Amb n) (_hO : Bg.SpinSkew O) (_hO₁ : ‖O‖ ≤ 1)
      (_hgood : ∀ e : EdgeOf G, (T.graphDist x e.1 : ℝ) ≤ D → ‖T.diff q e‖ < u)
      (_hclip : DifferentiableAt ℝ (fun t => clippedSmooth T F M u R (siteCurve x O q t)) 0),
      let w : LocWord G n := [(x, O)]
      |locWordDeriv w (frozenSmooth T F u (LocWithin T rad) q) q -
        locWordDeriv w (clippedSmooth T F M u R) q| ≤
        C * (M : ℝ) ^ 2 * δ * u⁻¹ * Real.exp (-32 * R) := by
  classical
  obtain ⟨C, hC, htail⟩ := frozen_smooth_bound 1 (by decide) (by decide)
  refine ⟨C, hC, ?_⟩
  intro G _ _ n T M u δ R rad D hu hu' F hF hcut hdist q x O hO hO₁ hgood hclip w
  let light (P : Finset G) : Prop := (T.load M P : ℝ) ≤ R
  let J := frozenSmooth T F u light q
  let V := frozenSmooth T F u (fun P => LocWithin T rad P ∧ ¬ light P) q
  have hdiam (P : Finset G) (hp : light P) (y z : G) (hy : y ∈ P) (hz : z ∈ P) :
      (T.graphDist y z : ℝ) ≤ 3 * (M : ℝ) * R := by
    have h : (T.graphDist y z : ℝ) ≤ 3 * (M : ℝ) * T.load M P := by
      rw [mul_assoc]
      exact_mod_cast load_distance T hF.scale_pos hy hz
    exact h.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have he (z : Config G n) : frozenSmooth T F u (LocWithin T rad) q z = J z + V z := by
    simp only [J, V, frozenSmooth, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun P _ =>
      Finset.sum_congr rfl fun X _ => ?_
    by_cases hP : light P
    · have hw : LocWithin T rad P := fun y hy z hz => (hdiam P hP y z hy hz).trans hcut
      simp [hP, hw]
    · simp [hP]
  let p := fun t => siteCurve x O q t
  let B (o : G) (P : Finset G) (X : Finset (EdgeOf G)) (z : Config G n) :=
    (if light P then F o P X z * torusMask T u X z else 0) -
      if T.Short u X q ∧ light P then F o P X z else 0
  have hB (o P X) : ∀ᶠ t in 𝓝 0, B o P X (p t) = B o P X q := by
    by_cases hP : light P
    · by_cases hF₀ : F o P X = 0
      · exact Eventually.of_forall (fun t => by simp [B, hF₀])
      by_cases hx : x ∈ T.sites X
      · have hsites := (hF.supp o P X hF₀).2.1
        have hshort (e : EdgeOf G) (he : e ∈ X) : ‖T.diff q e‖ < u :=
          hgood e ((hdiam P hP x e.1 (hsites hx) (hsites (Finset.mem_union_left _
            (Finset.mem_image_of_mem Prod.fst he)))).trans hdist)
        have hs (e : X) : ∀ᶠ t in 𝓝 0, ‖T.diff (p t) e.1‖ < u := by
          have hnorm : Continuous (fun q : Config G n => ‖T.diff q e.1‖) :=
            (((continuous_apply (T.tip e.1)).subtype_val).sub
              (continuous_apply e.1.1).subtype_val).norm
          have hcont : Continuous (fun t : ℝ => ‖T.diff (p t) e.1‖) :=
            hnorm.comp (siteCurve_continuous_time x hO q)
          have hq' : ‖T.diff (p 0) e.1‖ < u := by
            change ‖T.diff (siteCurve x O q 0) e.1‖ < u
            rw [siteCurve_zero x hO q]
            exact hshort e.1 e.2
          exact hcont.continuousAt.eventually_lt continuousAt_const hq'
        have hbase : T.Short u X q := fun e he => (hshort e he).le
        filter_upwards [Filter.eventually_all.mpr hs] with t ht
        have hs' : T.Short u X (p t) := fun e he => (ht ⟨e, he⟩).le
        simp [B, hP, hbase, mask_plateau T hu _ hs', mask_plateau T hu _ hbase]
      · apply Eventually.of_forall
        intro t
        have h (y : G) (hy : y ∈ T.sites X) : p t y = q y := by
          apply Subtype.ext
          have hne : y ≠ x := fun he => hx (by simpa only [he] using hy)
          rw [show p t = siteCurve x O q t from rfl, siteCurve_apply x hO, ite_eq_right hne]
        have hcc : F o P X (p t) * torusMask T u X (p t) =
            F o P X q * torusMask T u X q := clip_eq_constant T hF o P X x hO q hx t
        simp only [B, hP, ite_true, and_true]
        rw [hcc, hF.isLocal o P X h]
    · exact Eventually.of_forall fun t => by simp [B, hP]
  have hmain : (fun t => clippedSmooth T F M u R (p t) - J (p t)) =ᶠ[𝓝 0]
      (fun _ => clippedSmooth T F M u R q - J q) := by
    filter_upwards [Filter.eventually_all.mpr (fun o => Filter.eventually_all.mpr
      (fun P => Filter.eventually_all.mpr (fun X => hB o P X)))] with t ht
    simp only [clippedSmooth, J, frozenSmooth, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun P _ =>
      Finset.sum_congr rfl fun X _ => ht o P X
  have hJ := (frozen_along T hu hu' hF light q x O hO hO₁).hasDerivAt
  have hV := (frozen_along T hu hu' hF (fun P => LocWithin T rad P ∧ ¬ light P)
    q x O hO hO₁).hasDerivAt
  have hder : deriv (fun t => clippedSmooth T F M u R (p t)) 0 -
      deriv (fun t => J (p t)) 0 = 0 :=
    (hclip.hasDerivAt.sub hJ).unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq hmain)
  have hfull := (hJ.add hV).congr_of_eventuallyEq (Eventually.of_forall (fun t => he (p t)))
  have hw : w.IsUnit := by simpa [w, LocWord.IsUnit] using And.intro hO hO₁
  rw [wordDeriv_singleton x O q _ hfull, wordDeriv_singleton x O q _ hclip.hasDerivAt,
    show deriv (fun t => clippedSmooth T F M u R (p t)) 0 =
      deriv (fun t => J (p t)) 0 from sub_eq_zero.mp hder, add_sub_cancel_left,
    ← wordDeriv_singleton x O q _ hV]
  simpa using htail T F hF hu hu' (fun P => LocWithin T rad P ∧ ¬ light P) q q
    (fun X hX e he => (hX e he).trans_lt (by linarith)) R
    (fun P h => (lt_of_not_ge h.2).le) w rfl hw

end SigmaModel.SpinRough



