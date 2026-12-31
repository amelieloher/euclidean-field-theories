module

public import YMFlow.M3.Proofs.Reduction.W.GT

/-!
(Copied from `YMFlow.M3.Proofs.Ward.CvG` (proof of l.ward), namespace `YMFlow.M3.Proofs.Reduction`.)
# l.ward, helper: the covariance of the bundle `mkVD` from the covariance of its data at each `t`

`GaugeC`: the covariance of the vector fields of the gauge transformations and of the Haar density near `Y = 0`. `ActCv`: the
covariance of the list of the derivatives of an action. Together they give `CvOk` for the bundle of the coefficients.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {Ix : Type}

section derivs

variable {ι : Type} [Fintype ι] {f : ι → Lie N → Lie N} (c : ι → ℝ) (L L' : Lie N →L[ℝ] Lie N) {F : Lie N → Lie N}

end derivs

variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix} {v : Ix → GLab N → ℝ → Lie N → Lie N}
  {h : Ix → ℝ → Lie N → ℝ}

variable [DecidableEq Ix]

theorem GaugeC.r1 (gc : Lib.Ward.GaugeC X dF dG v h) (g : Lib.Ward.GaugeV_Reduction supp v h) (sF : Lib.Ward.SOk dF) (u : Pt ℤ) (s' s : Ix) (x : Pt ℤ)
    (r' r β : LieIdx N) (t : ℝ) : Lib.Ward.vD1 v (dF.shift u s', r') (dF.shift u s, r) (dG.shift u x, β) t =
      ∑ b, Lib.Taylor.phT X t u (dF.pos s') b r' * ∑ a, Lib.Taylor.phT X t u (dF.pos s) a r *
        ∑ d, Lib.Taylor.phT X t u (dG.pos x) d β * Lib.Ward.vD1 v (s', b) (s, a) (x, d) t := by
  unfold Lib.Ward.vD1
  by_cases e : s' = s
  · subst e
    simp only [if_true]
    rw [(Lib.Ward.fderiv_tr _ _ _ (fun d => g.df s' (x, d) t) (gc.cv u s' x β t)).self_of_nhds, map_zero, Lib.Ward.inner_matAct_tr, Lib.Ward.matActL_basis]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
    rw [Lib.Misc.triple_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring
  · have e' : dF.shift u s' ≠ dF.shift u s := fun q => e ((sF.bij u).1 q)
    simp [e, e']

theorem GaugeC.r2 (gc : Lib.Ward.GaugeC X dF dG v h) (g : Lib.Ward.GaugeV_Reduction supp v h) (sF : Lib.Ward.SOk dF) (u : Pt ℤ) (s' s'' s : Ix) (x : Pt ℤ)
    (r' r'' r β : LieIdx N) (t : ℝ) :
    Lib.Ward.vD2 v (dF.shift u s', r') (dF.shift u s'', r'') (dF.shift u s, r) (dG.shift u x, β) t =
      ∑ b, Lib.Taylor.phT X t u (dF.pos s') b r' * ∑ b', Lib.Taylor.phT X t u (dF.pos s'') b' r'' * ∑ a, Lib.Taylor.phT X t u (dF.pos s) a r *
        ∑ d, Lib.Taylor.phT X t u (dG.pos x) d β * Lib.Ward.vD2 v (s', b) (s'', b') (s, a) (x, d) t := by
  unfold Lib.Ward.vD2
  by_cases e : s' = s ∧ s'' = s
  · obtain ⟨e1, e2⟩ := e
    subst e1 e2
    simp only [and_self, if_true]
    rw [Lib.Ward.fderiv2_tr _ _ _ (fun d => g.df s'' (x, d) t) (fun d => g.ddf s'' (x, d) t) (g.ddf _ _ t) (gc.cv u s'' x β t),
      Lib.Ward.inner_matAct_tr, Lib.Ward.matActL_basis, Lib.Ward.matActL_basis]
    simp only [map_sum, map_smul, sum_apply, smul_apply, inner_sum, inner_smul_right, Finset.mul_sum]
    rw [Lib.Ward.sum_rot4]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun d _ => by ring
  · have e' : ¬(dF.shift u s' = dF.shift u s ∧ dF.shift u s'' = dF.shift u s) :=
      fun q => e ⟨(sF.bij u).1 q.1, (sF.bij u).1 q.2⟩
    simp [e, e']

theorem GaugeC.rh (gc : Lib.Ward.GaugeC X dF dG v h) (g : Lib.Ward.GaugeV_Reduction supp v h) (sF : Lib.Ward.SOk dF) (u : Pt ℤ) (s' s : Ix)
    (r' r : LieIdx N) (t : ℝ) : Lib.Ward.vH2 h (dF.shift u s', r') (dF.shift u s, r) t =
      ∑ b, Lib.Taylor.phT X t u (dF.pos s') b r' * ∑ a, Lib.Taylor.phT X t u (dF.pos s) a r * Lib.Ward.vH2 h (s', b) (s, a) t := by
  unfold Lib.Ward.vH2
  by_cases e : s' = s
  · subst e
    simp only [if_true]
    rw [Lib.Ward.fderiv2_comp _ (g.hsm s' t 2) (gc.ch u s' t), Lib.Ward.matActL_basis, Lib.Ward.matActL_basis]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  · have e' : dF.shift u s' ≠ dF.shift u s := fun q => e ((sF.bij u).1 q)
    simp [e, e']

/-! ### Passage to the coefficients -/

/-- **The bundle `mkVD` is covariant.** -/
theorem mkVD_cv {wF : Ix × LieIdx N → ℝ} {wG : GLab N → ℝ} {Φ W : List (Ix × LieIdx N) → ℝ → ℝ} (gc : Lib.Ward.GaugeC X dF dG v h)
    (g : Lib.Ward.GaugeV_Reduction supp v h) (gt : Lib.Ward.GaugeT v h) (sF : Lib.Ward.SOk dF) (a : ActCd Φ) (b : ActCd W) (ca : Lib.Ward.ActCv X dF Φ)
    (cb : Lib.Ward.ActCv X dF W) : Lib.Ward.CvOk X dF dG (Lib.Ward.mkVD wF wG supp v h Φ W) where
  K := ca.c2 a.cd
  S := ca.c3 a.cd
  V4 := ca.c4 a.cd
  W1 := cb.c1 b.cd
  D := fun u s x r β => by
    refine (congrArg Lib.Ward.tT (funext fun t => gc.r0 u s x r β t)).trans ?_
    exact Lib.Ward.tT_ph (fun _ => Lib.Ward.cd_ph (fun _ => gt.c0 _ _) _ _ _ _) (fun _ => Lib.Ward.tT_ph (fun _ => gt.c0 _ _) (fun _ => rfl) _ _ _ _) _ _ _ _
  D1 := fun u s s' x r r' β => by
    refine (congrArg Lib.Ward.tT (funext fun t => (GaugeC.r1 gc) g sF u s s' x r r' β t)).trans ?_
    exact Lib.Ward.tT_ph (fun _ => Lib.Ward.cd_ph (fun _ => Lib.Ward.cd_ph (fun _ => gt.c1 _ _ _) _ _ _ _) _ _ _ _) (fun _ =>
      Lib.Ward.tT_ph (fun _ => Lib.Ward.cd_ph (fun _ => gt.c1 _ _ _) _ _ _ _) (fun _ => Lib.Ward.tT_ph (fun _ => gt.c1 _ _ _) (fun _ => rfl) _ _ _ _)
        _ _ _ _) _ _ _ _
  D2 := fun u s s' s'' x r r' r'' β => by
    refine (congrArg Lib.Ward.tT (funext fun t => (GaugeC.r2 gc) g sF u s s' s'' x r r' r'' β t)).trans ?_
    exact Lib.Ward.tT_ph (fun _ => Lib.Ward.cd_ph (fun _ => Lib.Ward.cd_ph (fun _ => Lib.Ward.cd_ph (fun _ => gt.c2 _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) (fun _ =>
      Lib.Ward.tT_ph (fun _ => Lib.Ward.cd_ph (fun _ => Lib.Ward.cd_ph (fun _ => gt.c2 _ _ _ _) _ _ _ _) _ _ _ _) (fun _ =>
        Lib.Ward.tT_ph (fun _ => Lib.Ward.cd_ph (fun _ => gt.c2 _ _ _ _) _ _ _ _) (fun _ => Lib.Ward.tT_ph (fun _ => gt.c2 _ _ _ _) (fun _ => rfl)
          _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _
  W2 := fun u s s' r r' => by
    refine (congrArg Lib.Ward.tT (funext fun t => ?_)).trans (Lib.Ward.tT_ph (F := fun a t => ∑ b, Lib.Taylor.phT X t u (dF.pos s') b r' *
      (W [(s, a), (s', b)] t + Lib.Ward.vH2 h (s, a) (s', b) t)) (fun _ => Lib.Ward.cd_ph (fun _ => (b.cd _ _).add (gt.ch _ _)) _ _ _ _) (fun _ =>
        Lib.Ward.tT_ph (fun _ => (b.cd _ _).add (gt.ch _ _)) (fun _ => rfl) _ _ _ _) _ _ _ _)
    have e := cb u t (s, r) [(s', r')]
    rw [show W [(dF.shift u s, r), (dF.shift u s', r')] t = _ from e, (GaugeC.rh gc) g sF]
    simp only [Lib.Ward.ntw, mul_add, Finset.sum_add_distrib]

end YMFlow.M3.Proofs.Reduction
