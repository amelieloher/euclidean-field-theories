module

public import SigmaModel.Statements.Obs.Gaussian
public import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra

/-! # `TangentBounds` (L1125–L1154)

The two inverse estimates use the finite weighted row and column sums of the
resolvent identities in L1143.
-/

public section

open scoped Matrix

namespace SigmaModel.GaussianBounds

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private abbrev Bound {V : Type} [Norm V] (d : ι → ι → ℝ) (a : ℝ)
    (K : ι → ι → V) (r : ℝ) :=
  Bg.KernelBound d a K r r

private abbrev MBound (d : ι → ι → ℝ) (a : ℝ) (K : Matrix ι ι ℝ) (r : ℝ) :=
  Bound d a (fun x y => K x y) r

omit [DecidableEq ι] in
private theorem bound_iff {V : Type} [Norm V] {d : ι → ι → ℝ} {a r : ℝ}
    {K : ι → ι → V} :
    Bound d a K r ↔
      (∀ x, ∑ y, Real.exp (a * d x y) * ‖K x y‖ ≤ r) ∧
      (∀ y, ∑ x, Real.exp (a * d x y) * ‖K x y‖ ≤ r) := by
  simp [Bg.KernelBound, tsum_fintype, Summable.of_finite]

omit [DecidableEq ι] in
private theorem add_majorant {V : Type} [Norm V] {d : ι → ι → ℝ} {a r q u v : ℝ}
    {K : ι → ι → V} {A B : Matrix ι ι ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : MBound d a A r) (hB : MBound d a B q)
    (h : ∀ x y, ‖K x y‖ ≤ u * ‖A x y‖ + v * ‖B x y‖) :
    Bound d a K (u * r + v * q) := by
  change Bound d a (fun x y => A x y) r at hA
  change Bound d a (fun x y => B x y) q at hB
  rw [bound_iff] at hA hB ⊢
  constructor
  · intro x
    calc
      _ ≤ ∑ y, (u * (Real.exp (a * d x y) * ‖A x y‖) +
          v * (Real.exp (a * d x y) * ‖B x y‖)) := by
        apply Finset.sum_le_sum
        intro y _
        simpa only [mul_add, mul_left_comm] using
          mul_le_mul_of_nonneg_left (h x y) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (hA.1 x) hu)
          (mul_le_mul_of_nonneg_left (hB.1 x) hv)
  · intro y
    calc
      _ ≤ ∑ x, (u * (Real.exp (a * d x y) * ‖A x y‖) +
          v * (Real.exp (a * d x y) * ‖B x y‖)) := by
        apply Finset.sum_le_sum
        intro x _
        simpa only [mul_add, mul_left_comm] using
          mul_le_mul_of_nonneg_left (h x y) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (hA.2 y) hu)
          (mul_le_mul_of_nonneg_left (hB.2 y) hv)

omit [Fintype ι] [DecidableEq ι] in
private theorem enlarge {V : Type} [Norm V] {d : ι → ι → ℝ} {a r q : ℝ}
    {K : ι → ι → V} (h : Bound d a K r) (hrq : r ≤ q) : Bound d a K q :=
  ⟨fun x => ⟨(h.1 x).1, (h.1 x).2.trans hrq⟩, fun y => ⟨(h.2 y).1, (h.2 y).2.trans hrq⟩⟩

omit [DecidableEq ι] in
private theorem weaken {V : Type} [SeminormedAddCommGroup V] {d : ι → ι → ℝ} {a b r q : ℝ}
    {K : ι → ι → V} (hd : ∀ x y, 0 ≤ d x y) (hab : a ≤ b) (hrq : r ≤ q)
    (h : Bound d b K r) : Bound d a K q := by
  rw [bound_iff] at h ⊢
  have hentry (x y : ι) :
      Real.exp (a * d x y) * ‖K x y‖ ≤ Real.exp (b * d x y) * ‖K x y‖ :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hab (hd x y))) (norm_nonneg _)
  exact ⟨fun x => (Finset.sum_le_sum fun y _ => hentry x y).trans ((h.1 x).trans hrq),
    fun y => (Finset.sum_le_sum fun x _ => hentry x y).trans ((h.2 y).trans hrq)⟩

omit [DecidableEq ι] in
private theorem bound_mul {d : ι → ι → ℝ} {a r q : ℝ} {A B : Matrix ι ι ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hq : 0 ≤ q) (hA : MBound d a A r)
    (hB : MBound d a B q) : MBound d a (A * B) (r * q) := by
  have h := (Bg.KernelProduct.proof ι ι ι ℝ d d d a A B r r q q
    ha hr hr hq hq hd hd ht hA hB).2
  have he : (fun x z => ∑' y, A x y * B y z) = (fun x z => (A * B) x z) := by
    funext x z
    rw [tsum_fintype, Matrix.mul_apply]
  rw [he] at h
  exact h

omit [DecidableEq ι] in
private theorem bound_transpose {d : ι → ι → ℝ} {a r : ℝ} {A : Matrix ι ι ℝ}
    (hs : ∀ x y, d x y = d y x) (h : MBound d a A r) : MBound d a Aᵀ r := by
  change Bound d a (fun x y => A x y) r at h
  change Bound d a (fun x y => Aᵀ x y) r
  rw [bound_iff] at h ⊢
  exact ⟨fun x => by simpa only [Matrix.transpose_apply, hs x] using h.2 x,
    fun y => by simpa only [Matrix.transpose_apply, hs y] using h.1 y⟩

omit [DecidableEq ι] in
private theorem bound_fixed_sub {d : ι → ι → ℝ} {a r q : ℝ} {K B X : Matrix ι ι ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hsmall : r ≤ 1 / 2)
    (hK : MBound d a K r) (hB : MBound d a B q) (hX : X = B - K * X) :
    MBound d a X (2 * q) := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    change Bound d a (fun x y => X x y) (2 * q)
    rw [bound_iff]
    exact ⟨fun x => isEmptyElim x, fun y => isEmptyElim y⟩
  | inr hn =>
    let row (x : ι) := ∑ y, Real.exp (a * d x y) * ‖X x y‖
    let col (y : ι) := ∑ x, Real.exp (a * d x y) * ‖X x y‖
    have hu : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let R := Finset.univ.sup' hu row
    let Q := Finset.univ.sup' hu col
    let M := max R Q
    have hrow (x : ι) : row x ≤ R := Finset.le_sup' row (Finset.mem_univ x)
    have hcol (y : ι) : col y ≤ Q := Finset.le_sup' col (Finset.mem_univ y)
    obtain ⟨x₀⟩ := hn
    have hM : 0 ≤ M := (show 0 ≤ row x₀ by dsimp [row]; positivity).trans
      ((hrow x₀).trans (le_max_left _ _))
    have hXB : MBound d a X M := bound_iff.mpr
      ⟨fun x => (hrow x).trans (le_max_left _ _),
        fun y => (hcol y).trans (le_max_right _ _)⟩
    have hprod := bound_mul hd ht ha hr hM hK hXB
    have hnew : MBound d a X (q + r * M) := by
      have h := add_majorant zero_le_one zero_le_one hB hprod
        (K := fun x y => X x y) (fun x y => by
          have he := congrArg (fun Z : Matrix ι ι ℝ => Z x y) hX
          change X x y = B x y - (K * X) x y at he
          rw [he, one_mul, one_mul]
          exact norm_sub_le _ _)
      simpa only [one_mul] using h
    change Bound d a (fun x y => X x y) (q + r * M) at hnew
    rw [bound_iff] at hnew
    have hm : M ≤ q + r * M := max_le
      (Finset.sup'_le hu _ fun x _ => hnew.1 x)
      (Finset.sup'_le hu _ fun y _ => hnew.2 y)
    exact enlarge hXB (by nlinarith [mul_le_mul_of_nonneg_right hsmall hM])

private theorem bound_inverse_diff {d : ι → ι → ℝ} {a q ε : ℝ} {A C : Matrix ι ι ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hs : ε ≤ 1 / 2)
    (hC : C.PosDef) (hA : MBound d a A q) (hK : MBound d a (A * C - 1) ε) :
    MBound d a (C⁻¹ - A) (2 * q * ε) := by
  have hc := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
  have he : C⁻¹ - A = -((A * C - 1) * C⁻¹) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hc, Matrix.mul_one, neg_sub]
  have hI : MBound d a C⁻¹ (2 * q) :=
    bound_fixed_sub hd ht ha hε hs hK hA (by
      calc
        C⁻¹ = A + (C⁻¹ - A) := by abel
        _ = _ := by rw [he]; abel)
  have hprod := bound_mul hd ht ha hε (by positivity) hK hI
  have he' : (fun x y => (C⁻¹ - A) x y) = fun x y => (-((A * C - 1) * C⁻¹)) x y :=
    congrArg (fun M : Matrix ι ι ℝ => fun x y => M x y) he
  change Bound d a (fun x y => (C⁻¹ - A) x y) (2 * q * ε)
  rw [he']
  have hp : Bound d a (fun x y => ((A * C - 1) * C⁻¹) x y) (ε * (2 * q)) := hprod
  have hconst : 2 * q * ε = ε * (2 * q) := by ring
  simpa only [Bg.KernelBound, Matrix.neg_apply, norm_neg, hconst] using hp

private theorem bound_radial_inverse {d : ι → ι → ℝ} {a q r : ℝ}
    {C E : Matrix ι ι ℝ} (hd : ∀ x y, 0 ≤ d x y) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : r ≤ 1 / 2) (hC : C.PosDef)
    (hCb : MBound d a C q) (hK : MBound d a (C * E) r) :
    MBound d a (C⁻¹ + E)⁻¹ (2 * q) := by
  by_cases h : IsUnit (C⁻¹ + E).det
  · have hc := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
    have hN := Matrix.mul_nonsing_inv (C⁻¹ + E) h
    have he : (1 + C * E) * (C⁻¹ + E)⁻¹ = C := by
      rw [← hc, ← Matrix.mul_add, Matrix.mul_assoc, hN, Matrix.mul_one]
    apply bound_fixed_sub hd ht ha hr hs hK hCb
    rw [Matrix.add_mul, Matrix.one_mul] at he
    exact eq_sub_of_add_eq he
  · have hzero : Bound d a (fun _ _ : ι => (0 : ℝ)) (2 * q) :=
      bound_iff.mpr (by simp [show 0 ≤ 2 * q by positivity])
    exact (congrArg (fun M : Matrix ι ι ℝ => MBound d a M (2 * q))
      (Matrix.nonsing_inv_apply_not_isUnit _ h)).mpr hzero

private theorem tangL_apply {n : ℕ} (v w : Amb n) : tangL v w = tang v w := rfl

private theorem tangL_norm {n : ℕ} (e : Sph n) : ‖tangL (e : Amb n)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Amb n)
  simp only [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
    norm_eq_of_mem_sphere]
  linarith

private theorem spin_sub_norm {n : ℕ} (u v : Sph n) : ‖(u : Amb n) - v‖ ≤ 2 := by
  simpa [norm_eq_of_mem_sphere, one_add_one_eq_two] using norm_sub_le (u : Amb n) (v : Amb n)

private theorem radial_mixed_bounds {n : ℕ} {d : ι → ι → ℝ} {a q s ε : ℝ}
    (T : ι → Sph n) (C A : Matrix ι ι ℝ)
    (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hA : MBound d a A q) (hI : MBound d a (C⁻¹ - A) (2 * q * ε))
    (hT : ∀ x y, A x y ≠ 0 → ‖(T x : Amb n) - T y‖ ≤ s) :
    Bound d a (radialError C T) (4 * q * (s ^ 2 + ε)) ∧
      Bound d a (mixedError C T) (4 * q * (s + ε)) := by
  have hsplit (x y : ι) : ‖C⁻¹ x y‖ ≤ ‖A x y‖ + ‖(C⁻¹ - A) x y‖ := by
    simpa only [Matrix.sub_apply, add_sub_cancel] using
      norm_add_le (A x y) (C⁻¹ x y - A x y)
  have hproj (x y : ι) : ‖tang (T x : Amb n) (T y : Amb n)‖ ≤ 2 := by
    rw [← tangL_apply]
    calc
      _ ≤ 2 * ‖(T y : Amb n)‖ := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (tangL_norm (T x)) (norm_nonneg _))
      _ = 2 := by rw [norm_eq_of_mem_sphere, mul_one]
  have hproj' (x y : ι) (h : A x y ≠ 0) :
      ‖tang (T x : Amb n) (T y : Amb n)‖ ≤ 2 * s := by
    have he : tangL (T x : Amb n) (T y : Amb n) =
        tangL (T x : Amb n) ((T y : Amb n) - T x) := by
      rw [map_sub, tangL_apply _ (T x : Amb n)]
      simp [tang, norm_eq_of_mem_sphere]
    rw [← tangL_apply, he]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul (tangL_norm (T x)) (hT x y h) (norm_nonneg _) (by norm_num)
  constructor
  · have hb := add_majorant (K := radialError C T)
      (by positivity : 0 ≤ s ^ 2 / 2) (by norm_num : 0 ≤ (2 : ℝ)) hA hI
      (fun x y => by
        have he : ‖radialError C T x y‖ =
            (‖(T x : Amb n) - T y‖ ^ 2 / 2) * ‖C⁻¹ x y‖ := by
          simp only [radialError, norm_mul, Real.norm_eq_abs, abs_div, abs_neg,
            abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
            abs_of_nonneg (sq_nonneg ‖(T x : Amb n) - T y‖)]
          ring
        rw [he]
        refine (mul_le_mul_of_nonneg_left (hsplit x y) (by positivity)).trans ?_
        rw [mul_add]
        apply add_le_add
        · by_cases hz : A x y = 0
          · simp [hz]
          · gcongr
            exact hT x y hz
        · have hn := spin_sub_norm (T x) (T y)
          have hp := pow_le_pow_left₀ (norm_nonneg ((T x : Amb n) - T y)) hn 2
          exact mul_le_mul_of_nonneg_right (by norm_num at hp; linarith) (norm_nonneg _))
    exact enlarge hb (by nlinarith [mul_nonneg hq (sq_nonneg s)])
  · have hb := add_majorant (K := mixedError C T)
      (by positivity : 0 ≤ 2 * s) (by norm_num : 0 ≤ (2 : ℝ)) hA hI
      (fun x y => by
        simp only [mixedError, norm_smul]
        refine (mul_le_mul_of_nonneg_right (hsplit x y) (norm_nonneg _)).trans ?_
        rw [add_mul]
        apply add_le_add
        · rw [mul_comm (2 * s)]
          by_cases hz : A x y = 0
          · simp [hz]
          · exact mul_le_mul_of_nonneg_left (hproj' x y hz) (norm_nonneg _)
        · rw [mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left (hproj x y) (norm_nonneg _))
    exact enlarge hb (by nlinarith [mul_nonneg hq hs])

private theorem bound_tangent_error {ρ : Type} [Fintype ρ] {n : ℕ} {d : ι → ι → ℝ}
    {a u v w : ℝ} (D : Matrix ρ ι ℝ) (C : Matrix ι ι ℝ) (T : ι → Sph n)
    (hd : ∀ x y, 0 ≤ d x y) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (hs : ∀ x y, d x y = d y x) (ha : 0 ≤ a) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hI : MBound d a (C⁻¹ - Dᵀ * D) u) (hR : Bound d a (mixedError C T) v)
    (hN : MBound d a (C⁻¹ + radialError C T)⁻¹ w) :
    Bound d a (tangentError D C T) (4 * u + v * (w * v)) := by
  let R : Matrix ι ι ℝ := fun x y => ‖mixedError C T x y‖
  let N : Matrix ι ι ℝ := fun x y => ‖(C⁻¹ + radialError C T)⁻¹ x y‖
  have hRb : MBound d a R v := by
    change Bound d a (fun x y => ‖mixedError C T x y‖) v
    simpa only [Bg.KernelBound, Real.norm_of_nonneg (norm_nonneg (_ : Amb n))] using hR
  have hNb : MBound d a N w := by
    change Bound d a (fun x y => ‖(C⁻¹ + radialError C T)⁻¹ x y‖) w
    have hN' : Bound d a (fun x y => (C⁻¹ + radialError C T)⁻¹ x y) w := hN
    simpa only [Bg.KernelBound, Real.norm_of_nonneg (norm_nonneg (_ : ℝ))] using hN'
  have hp := bound_mul hd ht ha hv (mul_nonneg hw hv) hRb
    (bound_mul hd ht ha hw hv hNb (bound_transpose hs hRb))
  have h : Bound d a (tangentError D C T) (4 * u + 1 * (v * (w * v))) :=
    add_majorant (K := tangentError D C T) (by norm_num) zero_le_one hI hp (fun x y => by
      refine (norm_sub_le _ _).trans ?_
      apply add_le_add
      · rw [norm_smul, mul_comm (4 : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
            mul_le_mul (tangL_norm (T x)) (tangL_norm (T y)) (norm_nonneg _) (by norm_num))
      · rw [one_mul]
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ =>
          norm_sum_le _ _)).trans ?_
        apply le_trans _ (le_abs_self _)
        change _ ≤ ∑ z, R x z * ∑ z', N z z' * R y z'
        simp only [Finset.mul_sum, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
          innerSL_apply_norm, R, N]
        exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => le_of_eq (by ring))
  simpa only [one_mul] using h

end SigmaModel.GaussianBounds

namespace SigmaModel

open GaussianBounds

theorem TangentBounds.proof : TangentBounds.Stmt := by
  intro Cs hCs
  let K := 1 + 8 * Cs + 64 * Cs ^ 3 + 4 * Cs ^ 2
  refine ⟨K, min (1 / 2) (1 / (2 * K)), by dsimp [K]; positivity, ?_, ?_⟩
  · exact lt_min (by norm_num) (by dsimp [K]; positivity)
  intro ι ρ _ _ _ n T D C d a s ε hC hd _ hsym ht ha hs hε hsmall hA hCb hAC hT
  have hK : 0 < K := by dsimp [K]; positivity
  have hhalf : s + ε ≤ 1 / 2 := hsmall.trans (min_le_left _ _)
  have hεhalf : ε ≤ 1 / 2 := by linarith
  have hsq : s ^ 2 ≤ s := by nlinarith [mul_nonneg hs (show 0 ≤ 1 - s by linarith)]
  have hfinal : K * (s ^ 2 + ε) ≤ 1 / 2 := by
    have h := (add_le_add_left hsq ε).trans (hsmall.trans (min_le_right _ _))
    have h' := mul_le_mul_of_nonneg_left h hK.le
    have he : K * (1 / (2 * K)) = 1 / 2 := by field_simp
    rwa [he] at h'
  have hrate : a ≤ 2 * a := by linarith
  have hdif := bound_inverse_diff hd ht (by positivity) hCs.le hε hεhalf hC hA hAC
  have hIa := weaken hd hrate le_rfl hdif
  have hCa := weaken hd hrate le_rfl hCb
  obtain ⟨hE, hR⟩ := radial_mixed_bounds T C (Dᵀ * D) hCs.le hs
    (weaken hd hrate le_rfl hA) hIa hT
  have hCE := bound_mul hd ht ha.le hCs.le (by positivity) hCa hE
  have hx : 0 ≤ s ^ 2 + ε := by positivity
  have hK₁ : 4 * Cs ≤ K := by dsimp [K]; nlinarith
  have hK₂ : 4 * Cs ^ 2 ≤ K := by dsimp [K]; linarith [pow_nonneg hCs.le 3]
  have hCEle : Cs * (4 * Cs * (s ^ 2 + ε)) ≤ K * (s ^ 2 + ε) := by
    rw [← mul_assoc, show Cs * (4 * Cs) = 4 * Cs ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hK₂ hx
  have hN := bound_radial_inverse hd ht ha.le hCs.le (by positivity) (hCEle.trans hfinal)
    hC hCa hCE
  have hEt := bound_tangent_error D C T hd ht hsym ha.le
    (by positivity) (by positivity) hIa hR hN
  have hεsq : ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε (show 0 ≤ 1 - ε by linarith)]
  have hquadratic : (s + ε) ^ 2 ≤ 2 * (s ^ 2 + ε) := by nlinarith [sq_nonneg (s - ε)]
  have hEtle : 4 * (2 * Cs * ε) +
      (4 * Cs * (s + ε)) * (2 * Cs * (4 * Cs * (s + ε))) ≤ K * (s ^ 2 + ε) := by
    calc
      _ = 8 * Cs * ε + 32 * Cs ^ 3 * (s + ε) ^ 2 := by ring
      _ ≤ 8 * Cs * (s ^ 2 + ε) + 32 * Cs ^ 3 * (2 * (s ^ 2 + ε)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg s]) (by positivity))
          (mul_le_mul_of_nonneg_left hquadratic (by positivity))
      _ ≤ _ := by
        dsimp [K]
        nlinarith [mul_nonneg hx (show 0 ≤ 1 + 4 * Cs ^ 2 by positivity)]
  exact ⟨enlarge hE (mul_le_mul_of_nonneg_right hK₁ hx), enlarge hEt hEtle,
    enlarge hR (mul_le_mul_of_nonneg_right hK₁ (by positivity)), enlarge hCE hCEle, hfinal⟩

end SigmaModel
