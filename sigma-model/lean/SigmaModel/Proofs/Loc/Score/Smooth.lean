module

public import SigmaModel.Proofs.Loc.Score.Chart
public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates
public import SigmaModel.Proofs.Loc.Score.GoodGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Derivatives of the retained smooth errors in `LocChordScore`, L3065–L3070. -/

public section

namespace SigmaModel.LocScore

open Bg ObsJets ContinuousLinearMap

variable {G : Type} [AddCommGroup G] {n : ℕ}

omit [AddCommGroup G] in
open Classical in
private theorem singletonRotate_eq {j : G} {A : Amb n →L[ℝ] Amb n} (hA : SpinSkew A)
    (q : Config G n) (t : Fin 1 → ℝ) :
    rotateSpins (fun (_ : Fin 1) x => if x = j then matrixOfSkew A hA else 0) t q =
      siteCurve j A q (t 0) := by
  classical
  funext x
  apply Subtype.ext
  rw [rotateSpins_ambient, Fin.sum_univ_one, siteCurve_apply j hA]
  by_cases hx : x = j
  · subst x
    rw [ite_eq_left rfl, ite_eq_left rfl, matrixEnd_matrixOfSkew]
  · rw [ite_eq_right hx, ite_eq_right hx, Submodule.coe_zero, map_zero]
    have hz : t 0 • (0 : Amb n →L[ℝ] Amb n) = 0 := by
      ext1 v
      simp only [smul_apply, zero_apply, smul_zero]
    rw [hz, NormedSpace.exp_zero]
    rfl

private theorem smoothWord_of_regular {T : Periods G} {F : TermFamily ℝ n G}
    {M : ℕ} {o : G} {P : Finset G} {Y : Finset (EdgeOf G)} {u δ : ℝ}
    (hF : F.IsRegular T 8 M u 64 δ) (hu : 0 < u) (q : Config G n)
    (hY : T.Short u Y q) (j : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) :
    DifferentiableAt ℝ (fun t => F o P Y (siteCurve j R q t)) 0 := by
  classical
  let A : Fin 1 → G → Skew n := fun _ x => if x = j then matrixOfSkew R hR else 0
  have hshort : ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u := fun e he => (hY e he).trans_lt (by linarith)
  have h := (hF.smooth o P Y q hshort 1 A).differentiableAt (by norm_num)
  let D : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hd := (show DifferentiableAt ℝ (fun t => F o P Y (rotateSpins A t q)) (D 0) by
    rw [map_zero]; exact h).comp 0 D.differentiableAt
  convert hd using 1
  funext t
  exact congrArg (F o P Y) (singletonRotate_eq hR q (D t)).symm

private theorem smoothWord_scaled_bound {T : Periods G} {f : Config G n → ℝ}
    {o : G} {Y : Finset (EdgeOf G)} {u N : ℝ} (hu : 0 < u)
    (hN : T.JetLe 8 u o Y f N) (q : Config G n) (hY : T.Short u Y q)
    (j : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) (hRu : ‖R‖ ≤ u) :
    ‖locWordDeriv [(j, R)] f q‖ ≤ N := by
  classical
  obtain ⟨a, ha, hder⟩ := hN
  have hshort : ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u := fun e he => (hY e he).trans_lt (by linarith)
  have hpos (k : ℕ) (hk : k ≤ 8) : 0 ≤ a k :=
    (norm_nonneg _).trans (hder k hk q hshort 0 (by
      intro j x v
      simp only [Pi.zero_apply, Submodule.coe_zero, map_zero,
        LinearMap.zero_apply, norm_zero]
      positivity))
  let A : Fin 1 → G → Skew n := fun _ x => if x = j then matrixOfSkew R hR else 0
  have hA : ∀ (i : Fin 1) x v,
      ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ := by
    intro i x v
    by_cases hx : x = j
    · simp only [A, ite_eq_left hx, ← matrixEnd_apply, matrixEnd_matrixOfSkew]
      have hpow : 1 ≤ (1 + (T.graphDist x o : ℝ)) ^ 8 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (T.graphDist x o)])
      exact (R.le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (hRu.trans (le_mul_of_one_le_right hu.le hpow)) (norm_nonneg v))
    · simp only [A, ite_eq_right hx, Submodule.coe_zero, map_zero,
        LinearMap.zero_apply, norm_zero]
      positivity
  have he (t : Fin 1 → ℝ) : rotateSpins A t q = locSpinFlow [(j, R)] t q := by
    rw [singletonRotate_eq hR q]
    apply congrArg (fun τ : Fin 1 → ℝ => locSpinFlow [(j, R)] τ q)
    exact funext fun i => congrArg t (Fin.eq_zero i).symm
  refine le_trans (b := a 1) ?_ ((Finset.single_le_sum
    (fun k hk => hpos k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (by simp : 1 ∈ Finset.range (8 + 1))).trans ha)
  simpa only [he, locWordDeriv, List.length_cons, List.length_nil, Nat.zero_add]
    using hder 1 (by norm_num) q hshort A hA

open Classical in
/-- Retained smooth action terms, with the masks fixed at the base configuration. -/
@[expose] noncomputable def smoothAction {T : Periods G} [Fintype G]
    (F : TermFamily ℝ n G) (u r : ℝ) (base q : Config G n) : ℝ :=
  ∑ o, ∑ P, ∑ Y, if T.Short u Y base ∧ LocWithin T r P then F o P Y q else 0

theorem smoothAction_deriv_bound {T : Periods G} [Fintype G]
    {F : TermFamily ℝ n G} {M : ℕ} {u δ r : ℝ}
    (hF : F.IsRegular T 8 M u 64 δ) (hu : 0 < u) (hr : 0 ≤ r)
    (q : Config G n) (j : G) (R : Amb n →L[ℝ] Amb n)
    (hR : SpinSkew R) (hRu : ‖R‖ ≤ u) :
    ∃ v : ℝ, HasDerivAt (fun t => smoothAction (T := T) F u r q (siteCurve j R q t)) v 0 ∧
      |v| ≤ (2 * r + 1) ^ 2 * δ := by
  classical
  obtain ⟨N, hN, hsumN⟩ := hF.bound
  let S : Finset G := Finset.univ.filter fun o => T.graphDist j o ≤ ⌊r⌋₊
  let D (o : G) (P : Finset G) (Y : Finset (EdgeOf G)) :=
    if T.Short u Y q ∧ LocWithin T r P then locWordDeriv [(j, R)] (F o P Y) q else 0
  have hpos (o : G) (P : Finset G) (Y : Finset (EdgeOf G)) : 0 ≤ N o P Y := by
    obtain ⟨a, ha, h⟩ := hN o P Y
    apply le_trans ?_ ha
    apply Finset.sum_nonneg
    intro k hk
    have hk' : k ≤ 8 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    refine (norm_nonneg _).trans (h k hk' (fun _ => q j) (fun e he => ?_) 0 (fun i x v => ?_))
    · simpa [Periods.diff] using (show 0 < 4 * u by positivity)
    · simp only [Pi.zero_apply, Submodule.coe_zero, map_zero,
        LinearMap.zero_apply, norm_zero]
      positivity
  have hδ (o : G) : (∑ P, ∑ Y, N o P Y) ≤ δ := by
    rw [← Fintype.sum_prod_type fun p : Finset G × Finset (EdgeOf G) => N o p.1 p.2]
    refine (Finset.sum_le_sum fun p _ => ?_).trans (hsumN o Finset.univ)
    exact le_mul_of_one_le_left (hpos o p.1 p.2) (Real.one_le_exp (by positivity))
  have hd (o : G) (P : Finset G) (Y : Finset (EdgeOf G)) :
      HasDerivAt (fun t => if T.Short u Y q ∧ LocWithin T r P then
        F o P Y (siteCurve j R q t) else 0) (D o P Y) 0 := by
    unfold D
    split_ifs with h
    · have h' := (smoothWord_of_regular hF hu q h.1 j R hR
        (o := o) (P := P)).hasDerivAt
      exact h'.congr_deriv (wordDeriv_singleton j R q (F o P Y) h').symm
    · exact hasDerivAt_const 0 0
  have hzero (o : G) (P : Finset G) (Y : Finset (EdgeOf G)) (ho : o ∉ S) : D o P Y = 0 := by
    have hnot : r < (T.graphDist j o : ℝ) := by
      by_contra! hs
      exact ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Nat.le_floor_iff hr).mpr hs⟩)
    unfold D
    split_ifs with h
    · by_cases hFzero : F o P Y = 0
      · rw [hFzero]
        exact wordDeriv_singleton j R q _ (hasDerivAt_const 0 0)
      have hs := hF.supp o P Y hFzero
      have hj : j ∉ T.sites Y := fun hmem => (not_le_of_gt hnot)
        (h.2 j (hs.2.1 hmem) o (hs.2.1 hs.1))
      have hconst (t : ℝ) : F o P Y (siteCurve j R q t) = F o P Y q := by
        apply hF.isLocal o P Y
        intro x hx
        apply Subtype.ext
        rw [siteCurve_apply j hR, ite_eq_right (fun he : x = j => hj (he ▸ hx))]
      exact wordDeriv_singleton j R q _ (by
        simpa only [hconst] using hasDerivAt_const (0 : ℝ) (F o P Y q))
    · rfl
  have hD (o : G) (P : Finset G) (Y : Finset (EdgeOf G)) : |D o P Y| ≤ N o P Y := by
    unfold D
    split_ifs with h
    · exact (Real.norm_eq_abs _).symm ▸ smoothWord_scaled_bound hu (hN o P Y) q h.1 j R hR hRu
    · simpa using hpos o P Y
  refine ⟨∑ o, ∑ P, ∑ Y, D o P Y, ?_, ?_⟩
  · exact HasDerivAt.fun_sum fun o _ => HasDerivAt.fun_sum fun P _ =>
      HasDerivAt.fun_sum fun Y _ => hd o P Y
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h₀ (o : G) : |∑ P, ∑ Y, D o P Y| ≤ if o ∈ S then δ else 0 := by
      split_ifs with ho
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact (Finset.sum_le_sum fun P _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun Y _ => hD o P Y)).trans (hδ o)
      · simp [hzero o _ _ ho]
    refine (Finset.sum_le_sum fun o _ => h₀ o).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hδ' : 0 ≤ δ := le_trans (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hpos 0 _ _) (hδ 0)
    apply mul_le_mul_of_nonneg_right _ hδ'
    have hcard : (S.card : ℝ) ≤ (2 * (⌊r⌋₊ : ℝ) + 1) ^ 2 := by
      exact_mod_cast graphBallSize T j ⌊r⌋₊
    exact hcard.trans (by gcongr; exact Nat.floor_le hr)

end SigmaModel.LocScore

