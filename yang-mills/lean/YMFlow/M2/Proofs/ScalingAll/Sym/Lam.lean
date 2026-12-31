module

public import YMFlow.M2.Proofs.ScalingAll.Sym.Cov
public import YMFlow.M2.Proofs.ScalingAll.PairJ
public import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Torus.Torus06

/-!
# Covariance of `T̂_j`, of `Λ = C_m T̂_jᴴ K̂_{m+j}(ℓ·)` and of the long lifts `L_f`

`L_{σf}(σq) = s_f P(q) L_f(q)`; hence the integrand `L_fᴴ k̂ L_{f'}` of `J^*k` is covariant.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

theorem ap_smul' (σ : PointSym) (c : ℝ) (q : Dir → ℝ) : Lib.LatticeSym.ap σ (c • q) = c • Lib.LatticeSym.ap σ q := by
  funext b; simp only [Lib.LatticeSym.ap_def, Pi.smul_apply, smul_eq_mul]; ring

theorem star_exp' (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) := by
  exact (Complex.exp_conj z).symm

theorem geo_reflect (L : ℕ) (x : ℝ) :
    star (∑ n ∈ Finset.range L, Complex.exp (Complex.I * (n : ℂ) * (-(x : ℂ)))) *
        -Complex.exp (-((L : ℂ) * (x : ℂ)) * Complex.I) =
      -Complex.exp (-(x : ℂ) * Complex.I) *
        star (∑ n ∈ Finset.range L, Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) := by
  rw [star_sum, star_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ L - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.1 hn)
  have hL : 1 ≤ L := by have := Finset.mem_range.1 hn; omega
  simp only [star_exp', star_mul', star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_natCast]
  simp only [mul_neg, neg_mul, ← Complex.exp_add, neg_inj]
  congr 1
  rw [Nat.cast_sub hn', Nat.cast_sub hL]
  push_cast
  ring

theorem That_core (b r j : ℕ) (σ : PointSym) (q : Dir → ℝ) :
    (That b r j (realK (Lib.LatticeSym.ap σ q)))ᴴ * Pm σ (((b : ℝ) ^ j) • q) = Pm σ q * (That b r j (realK q))ᴴ := by
  ext c a
  unfold That Pm
  rw [diagonal_conjTranspose, diagonal_conjTranspose, diagonal_mul, mul_diagonal]
  simp only [sperm_apply, Pi.star_apply]
  by_cases hc : c = σ.1 a
  · subst hc
    simp only [if_true]
    rw [whatJ_cov, phs_eq, phs_eq]
    unfold realK
    rw [ap_self]
    simp only [Pi.smul_apply, smul_eq_mul]
    cases h : σ.2 (σ.1 a)
    · simp
    · simp only [if_true, star_mul', neg_one_mul]
      have := geo_reflect (b ^ j) (q a)
      push_cast at this ⊢
      linear_combination (star (whatJ b r j fun i => (q i : ℂ))) * this
  · simp [hc]

/-- **`T̂_j` under a point symmetry**: `T̂_j(σq)ᴴ = P(q) T̂_j(q)ᴴ P(ℓq)ᴴ`. -/
theorem That_cov (b r j : ℕ) (σ : PointSym) (q : Dir → ℝ) :
    (That b r j (realK (Lib.LatticeSym.ap σ q)))ᴴ =
      Pm σ q * (That b r j (realK q))ᴴ * (Pm σ (((b : ℝ) ^ j) • q))ᴴ := by
  rw [← That_core, Matrix.mul_assoc, Pm_mul_ct, Matrix.mul_one]

theorem ct_Pm_cancel (σ : PointSym) (q : Dir → ℝ) (X : Matrix Dir Dir ℂ) :
    (Pm σ q)ᴴ * (Pm σ q * X) = X := by
  rw [← Matrix.mul_assoc, ct_mul_Pm, Matrix.one_mul]

/-- **`Λ` under a point symmetry**. -/
theorem Lam_cov (p : BlockParams) {Km Kmj : Kern} (hT : Km.TransInv) (hS : Km.SymInv)
    (hT' : Kmj.TransInv) (hS' : Kmj.SymInv) (j : ℕ) (σ : PointSym) (q : Dir → ℝ) :
    Lam p Km Kmj j (Lib.LatticeSym.ap σ q) = Pm σ q * Lam p Km Kmj j q * (Pm σ (((p.b : ℝ) ^ j) • q))ᴴ := by
  unfold Lam
  rw [transInv_cov hT hS, That_cov, ← ap_smul', symbol_cov' hT' hS']
  simp only [Matrix.mul_assoc, ct_Pm_cancel]

theorem ct_sperm_mulVec_single (π : Equiv.Perm Dir) (u : Dir → ℂ) (a : Dir) :
    (sperm π u)ᴴ *ᵥ Pi.single (π a) 1 = star (u a) • Pi.single a 1 := by
  funext c
  rw [mulVec, dotProduct, Finset.sum_eq_single (π a)]
  · by_cases h : c = a
    · subst h; simp [conjTranspose_apply, sperm_apply]
    · have : ¬ π a = π c := fun h' => h (π.injective h').symm
      simp [conjTranspose_apply, sperm_apply, this, h]
  · intro d _ hd; simp [hd]
  · simp

theorem Pm_ct_single (σ : PointSym) (w : Dir → ℝ) (a : Dir) :
    (Pm σ w)ᴴ *ᵥ Pi.single (σ.1 a) 1 = star (phs σ w a) • Pi.single a 1 :=
  ct_sperm_mulVec_single _ _ _

theorem sg_base (σ : PointSym) (f : Link ℤ) : Lib.LatticeSym.sg σ f = Lib.LatticeSym.sg σ (0, f.2) := by
  rw [Lib.LatticeSym.sg_def, Lib.LatticeSym.sg_def]

theorem ewave_ap_ap (σ : PointSym) (w : Dir → ℝ) (x : Pt ℤ) : ewave (Lib.LatticeSym.ap σ w) (Lib.LatticeSym.ap σ x) = ewave w x := by
  rw [← Lib.Torus.ewave_ap, Lib.LatticeSym.ap_ap_inv]

theorem lift_scalar (σ : PointSym) (w : Dir → ℝ) (x : Pt ℤ) (a : Dir) :
    star (ewave (Lib.LatticeSym.ap σ w) (Lib.LatticeSym.ap σ x - Lib.Resolvent.fl σ (σ.1 a))) * star (phs σ w a) =
      ((Lib.LatticeSym.sg σ (x, a) : ℝ) : ℂ) * star (ewave w x) := by
  unfold phs
  have hs : star ((Lib.LatticeSym.sg σ (0, a) : ℝ) : ℂ) = ((Lib.LatticeSym.sg σ (0, a) : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [sub_eq_add_neg, ewave_add, ewave_ap_ap, star_mul', star_mul', hs, sg_base σ (x, a)]
  have h1 : star (ewave (Lib.LatticeSym.ap σ w) (-Lib.Resolvent.fl σ (σ.1 a))) * star (ewave (Lib.LatticeSym.ap σ w) (Lib.Resolvent.fl σ (σ.1 a))) = 1 := by
    rw [← star_mul', ← ewave_add, neg_add_cancel, Lib.OneStep.ewave_zero, star_one]
  linear_combination (((Lib.LatticeSym.sg σ (0, a) : ℝ) : ℂ) * star (ewave w x)) * h1

/-- **The long lifts under a point symmetry**: `L_{σf}(σq) = s_f P(q) L_f(q)`. -/
theorem longlift_cov (p : BlockParams) {Km Kmj : Kern} (hT : Km.TransInv) (hS : Km.SymInv)
    (hT' : Kmj.TransInv) (hS' : Kmj.SymInv) (j : ℕ) (σ : PointSym) (f : Link ℤ) (q : Dir → ℝ) :
    M2.LiftAll.longliftOf p Km Kmj j (unitField (Lib.LatticeSym.linkMap σ f)) (Lib.LatticeSym.ap σ q) =
      ((Lib.LatticeSym.sg σ f : ℝ) : ℂ) • (Pm σ q *ᵥ M2.LiftAll.longliftOf p Km Kmj j (unitField f) q) := by
  obtain ⟨x, a⟩ := f
  rw [longliftOf_unit, longliftOf_unit, Lam_cov p hT hS hT' hS', Lib.Resolvent.lk_eq, ← ap_smul']
  simp only
  rw [← mulVec_mulVec, ← mulVec_mulVec, Pm_ct_single, mulVec_smul, mulVec_smul, smul_smul,
    mulVec_smul, smul_smul]
  congr 1
  exact lift_scalar σ _ x a

theorem pair_unitary {U : Matrix Dir Dir ℂ} (hU : Uᴴ * U = 1) (K : Matrix Dir Dir ℂ) (v w : Dir → ℂ) :
    star (U *ᵥ v) ⬝ᵥ ((U * K * Uᴴ) *ᵥ (U *ᵥ w)) = star v ⬝ᵥ (K *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- **The integrand of `J^*k` under a point symmetry.** -/
theorem integrand_cov (p : BlockParams) {Km Kmj k : Kern} (hT : Km.TransInv) (hS : Km.SymInv)
    (hT' : Kmj.TransInv) (hS' : Kmj.SymInv) (hkT : k.TransInv) (hkS : k.SymInv) (j : ℕ)
    (σ : PointSym) (f f' : Link ℤ) (q : Dir → ℝ) :
    star (M2.LiftAll.longliftOf p Km Kmj j (unitField (Lib.LatticeSym.linkMap σ f)) (Lib.LatticeSym.ap σ q)) ⬝ᵥ
        (k.symbolK (Lib.LatticeSym.ap σ q) *ᵥ M2.LiftAll.longliftOf p Km Kmj j (unitField (Lib.LatticeSym.linkMap σ f')) (Lib.LatticeSym.ap σ q)) =
      ((Lib.LatticeSym.sg σ f * Lib.LatticeSym.sg σ f' : ℝ) : ℂ) * (star (M2.LiftAll.longliftOf p Km Kmj j (unitField f) q) ⬝ᵥ
        (k.symbolK q *ᵥ M2.LiftAll.longliftOf p Km Kmj j (unitField f') q)) := by
  rw [longlift_cov p hT hS hT' hS', longlift_cov p hT hS hT' hS', symbol_cov' hkT hkS σ q, star_smul,
    mulVec_smul, smul_dotProduct, dotProduct_smul, pair_unitary (ct_mul_Pm σ q)]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

end YMFlow.M2.Proofs.ScalingAll
