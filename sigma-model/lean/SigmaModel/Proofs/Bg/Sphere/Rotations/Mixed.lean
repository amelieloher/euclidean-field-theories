module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Mixed derivatives for RotWordFlow and RotWordSymmetric

Constant-direction words and their permutation invariance, used for the mixed
derivatives at L1074–L1078 and L3002–L3021.
-/

public section

namespace SigmaModel.Bg.RotationWords

variable {V W U : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

@[expose] noncomputable def directionWord : List V → (V → W) → V → W
  | [], F => F
  | v :: l, F => fun q => fderiv ℝ (directionWord l F) q v

theorem contDiffAt_directionWord (l : List V) (F : V → W) (q : V) (k : ℕ)
    (hF : ContDiffAt ℝ (k + l.length : ℕ) F q) :
    ContDiffAt ℝ k (directionWord l F) q := by
  induction l generalizing k with
  | nil => simpa only [List.length_nil, Nat.add_zero, directionWord] using hF
  | cons v l ih =>
    have h : ContDiffAt ℝ (k + 1 : ℕ) (directionWord l F) q :=
      ih (k + 1) (by
        rw [show k + 1 + l.length = k + (v :: l).length by simp; omega]
        exact hF)
    exact (h.fderiv_right (m := k) (by simp)).clm_apply contDiffAt_const

theorem directionWord_ofFn (k : ℕ) (v : Fin k → V) (F : V → W) (q : V)
    (hF : ContDiff ℝ k F) :
    directionWord (List.ofFn v) F q = iteratedFDeriv ℝ k F q v := by
  induction k generalizing q with
  | zero => simp [directionWord, List.ofFn_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hFk : ContDiff ℝ k F := hF.of_le (by simp)
    have he : directionWord (List.ofFn (Fin.tail v)) F =
        fun y => iteratedFDeriv ℝ k F y (Fin.tail v) := by
      funext y
      exact ih _ y hFk
    rw [List.ofFn_succ, directionWord]
    rw [show (fun i => v i.succ) = Fin.tail v from rfl, he]
    have hk : (k : WithTop ℕ∞) < ((k + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.lt_succ_self k
    exact ((hF.differentiable_iteratedFDeriv (m := k) hk) q
      |>.iteratedFDeriv_succ_apply_left' (m := v)).symm

theorem directionWord_perm (F : V → W) {l l' : List V} (hp : l.Perm l')
    (q : V) (hF : ContDiffAt ℝ l.length F q) :
    directionWord l F =ᶠ[nhds q] directionWord l' F := by
  induction hp with
  | nil => rfl
  | cons v hp ih =>
    have hd := ih (hF.of_le (by simp))
    exact hd.fderiv (𝕜 := ℝ) |>.fun_comp (fun f : V →L[ℝ] W => f v)
  | swap v w l =>
    have hd : ContDiffAt ℝ 2 (directionWord l F) q :=
      contDiffAt_directionWord l F q 2 (by
        rw [show 2 + l.length = (w :: v :: l).length by simp; omega]
        exact hF)
    filter_upwards [hd.eventually (by simp)] with y hy
    have hD := (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have he (a b : V) :
        fderiv ℝ (fun z => fderiv ℝ (directionWord l F) z b) y a =
          fderiv ℝ (fderiv ℝ (directionWord l F)) y a b := by
      rw [(hD.hasFDerivAt.clm_apply (hasFDerivAt_const b y)).fderiv]
      simp
    change fderiv ℝ (fun z => fderiv ℝ (directionWord l F) z v) y w =
      fderiv ℝ (fun z => fderiv ℝ (directionWord l F) z w) y v
    rw [he, he]
    exact hy.isSymmSndFDerivAt (by simp) w v
  | trans hp₁ _ ih₁ ih₂ =>
    exact (ih₁ hF).trans (ih₂ (by simpa only [hp₁.length_eq] using hF))

theorem directionWord_affine (L : U →L[ℝ] V) (b : V) (l : List U) (F : V → W)
    (hF : ContDiff ℝ l.length F) :
    directionWord l (fun y => F (L y + b)) =
      fun y => directionWord (l.map L) F (L y + b) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have he := ih (hF.of_le (by simp))
    have hd (y : U) : DifferentiableAt ℝ (directionWord (l.map L) F) (L y + b) := by
      refine (contDiffAt_directionWord (l.map L) F (L y + b) 1 ?_).differentiableAt (by simp)
      rw [List.length_map, Nat.add_comm]
      exact hF.contDiffAt
    funext y
    simp only [List.map_cons, directionWord, he]
    have hy := (hd y).hasFDerivAt.comp y (L.hasFDerivAt.add_const b)
    exact DFunLike.congr_fun hy.fderiv v

end SigmaModel.Bg.RotationWords
