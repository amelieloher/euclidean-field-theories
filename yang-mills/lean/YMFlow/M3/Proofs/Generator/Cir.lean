module

public import YMFlow.M3.Proofs.Generator.Smb
public import YMFlow.M3.Proofs.Generator.Rep
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Misc.XQ1

/-!
# l.generator, helper: the kernels of the continuum as symbols

The coefficients of `t^j`, `j ≤ 2`, of the kernels `G̊_R` and `N̊_R` times the cutoff `thc b` at the origin: scalar
functions (`cG`, `cN`) times the powers of `ad_X`; they are symbols of the orders `-2 + 2j` and `-3 + 2j`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Misc

variable {N : ℕ}

/-- Finitely many families. -/
theorem Sym.fin {ι T : Type} [Fintype T] {ℓ : ι → ℝ} {e : ℝ} {c : ℕ} (hℓ : ∀ i, 1 / 2 ≤ ℓ i) {f : T → ι → (Dir → ℝ) → ℝ}
    (h : ∀ t, Sym ℓ e c (f t)) : Sym (fun p : ι × T => ℓ p.1) e c (fun p => f p.2 p.1) := by
  choose K hK hb using fun t => (h t).bound
  refine ⟨fun p => (h p.2).smooth p.1, fun q => ∑ t, K t q, fun q => Finset.sum_nonneg fun t _ => hK t q, fun p q x => ?_⟩
  refine (hb p.2 p.1 q x).trans ?_
  have h1 := one_le_Lg_pow (hℓ p.1) (norm_nonneg x) c
  have h2 : K p.2 q ≤ ∑ t, K t q := Finset.single_le_sum (f := fun t => K t q) (fun t _ => hK t q) (Finset.mem_univ _)
  gcongr

theorem sym_esqInv {b : ℕ} (hb : 1 ≤ b) : Sym lr (-2) 0 (fun _ x => thc b x * (esq x)⁻¹) := by
  refine sym_hom hb lr_half (fun x hx => ?_) fun r hr x hx => ?_
  · exact (YMFlow.Lib.Torus.contDiff_esq.contDiffAt.inv (YMFlow.Lib.Misc.esq_ne hx)).contDiffWithinAt
  · rw [esq_smul, mul_inv, Real.rpow_neg hr.le]
    norm_num

theorem sym_esq : Sym lr 2 0 (fun _ => esq) :=
  sym_poly lr_half YMFlow.Lib.Torus.contDiff_esq fun r hr x _ => by rw [esq_smul]; norm_num

theorem sym_qfrak : Sym lr 2 0 (fun _ => qfrak) :=
  sym_poly lr_half (by unfold qfrak; fun_prop) fun r hr x _ => by rw [qfrak_smul]; norm_num

theorem sym_perp (i : Dir) : Sym lr 1 0 (fun _ x => perpV x i) :=
  sym_poly lr_half (by unfold perpV Matrix.mulVec dotProduct; fun_prop) fun r hr x _ => by rw [perpV_smul, Real.rpow_one]

theorem sym_one {b : ℕ} (hb : 1 ≤ b) : Sym lr 0 0 (fun _ => thc b) := by
  have := sym_hom (e := 0) hb lr_half (f := fun _ => 1) contDiffOn_const fun r _ x _ => by rw [Real.rpow_zero, one_mul]
  simpa only [mul_one] using this

theorem sym_logn {b : ℕ} (hb : 1 ≤ b) : Sym lr 0 1 (fun _ x => thc b x * Real.log (enorm4 x)) := by
  have hs : ContDiffOn ℝ ∞ (fun x => Real.log (enorm4 x)) {0}ᶜ := fun x hx => by
    have h1 : enorm4 x ≠ 0 := enorm4_ne_zero hx
    unfold enorm4 at h1 ⊢
    exact ((YMFlow.Lib.Torus.contDiff_esq.contDiffAt.sqrt (YMFlow.Lib.Misc.esq_ne hx)).log h1).contDiffWithinAt
  refine sym_th hb lr_half hs fun q => ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨2, fun x hx => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one, pow_one]
    have h1 := Lib.Poly.enorm4_le x
    have h2 : ‖x‖ ≤ enorm4 x := by simpa using YMFlow.Lib.Laplace.norm_pow_le_enorm4 x 1
    have h3 : 0 ≤ Real.log (enorm4 x) := Real.log_nonneg (hx.trans h2)
    have h4 : Real.log (enorm4 x) ≤ Real.log ((2 + ‖x‖) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_pow] at h4
    rw [abs_of_nonneg h3]
    unfold Lg
    push_cast at h4
    linarith
  · obtain ⟨K, hK, h⟩ := hom_bound (d := 0) (g := Real.log) hs (fun r hr x hx => by
      rw [enorm4_smul hr.le, Real.log_mul hr.ne' (enorm4_ne_zero hx), Real.rpow_zero, one_mul, add_comm]) q (Or.inl hq.ne')
    refine ⟨K * 2 ^ |(0 : ℝ) - q|, fun x hx => (h x (by rintro rfl; rw [norm_zero] at hx; linarith)).trans ?_⟩
    have h1 := rpow_wt hx ((0 : ℝ) - q)
    have h2 := one_le_Lg_pow (ℓ := 1 / 2) le_rfl (norm_nonneg x) 1
    calc K * ‖x‖ ^ ((0 : ℝ) - q) ≤ K * (2 ^ |(0 : ℝ) - q| * (1 + ‖x‖) ^ ((0 : ℝ) - q)) := mul_le_mul_of_nonneg_left h1 hK
      _ = K * 2 ^ |(0 : ℝ) - q| * (1 + ‖x‖) ^ ((0 : ℝ) - q) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem sym_log {b : ℕ} (hb : 1 ≤ b) : Sym lr 0 1 (fun R x => thc b x * varsig R.1 x) := by
  have h1 : Sym lr 0 1 (fun R _ => lr R) := sym_cst zero_le_one fun R r hr => by
    have := lr_half R
    have h2 : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by linarith), one_mul, pow_one]; unfold Lg; linarith
  have h2 := (sym_logn hb).sub (by simpa only [zero_add] using (sym_one hb).mul h1)
  have e : (fun (R : Rg) x => thc b x * Real.log (enorm4 x) - thc b x * lr R) = fun R x => thc b x * varsig R.1 x := by
    funext R x
    by_cases hx : x = 0
    · have : thc b x = 0 := thc_zero hb (by rw [hx, norm_zero]; positivity)
      rw [this, zero_mul, zero_mul, zero_mul, sub_zero]
    · rw [varsig, Real.log_div (enorm4_ne_zero hx) (by linarith [R.2])]; unfold lr; ring
  rwa [e] at h2

theorem sym_cmul {e : ℝ} {c : ℕ} {f : Rg → (Dir → ℝ) → ℝ} (r : ℝ) (h : Sym lr e c f) : Sym lr e c (fun R x => r * f R x) :=
  h.smul (a := fun _ => r) (A := |r|) fun _ => le_rfl

/-- The coefficients of `S̊_R`. -/
def cS0 (b : ℕ) (x : Dir → ℝ) : ℝ := Lib.Laplace.kap * (thc b x * (esq x)⁻¹)

def cS2 (b : ℕ) (R : ℝ) (x : Dir → ℝ) : ℝ :=
  -(Lib.Laplace.kap * ((1 / 64) * (thc b x * esq x) + (1 / 48) * (thc b x * varsig R x * qfrak x)))

theorem sym_cS0 {b : ℕ} (hb : 1 ≤ b) : Sym lr (-2) 1 (fun _ => cS0 b) :=
  (sym_cmul Lib.Laplace.kap (sym_esqInv hb)).mono lr_half le_rfl zero_le_one

theorem sym_cS2 {b : ℕ} (hb : 1 ≤ b) : Sym lr 2 1 (fun R => cS2 b R.1) := by
  have h1 := ((sym_one hb).mul sym_esq).mono lr_half (by norm_num : (0 : ℝ) + 2 ≤ 2) (by omega : 0 + 0 ≤ 1)
  have h2 := ((sym_log hb).mul sym_qfrak).mono lr_half (by norm_num : (0 : ℝ) + 2 ≤ 2) (by omega : 1 + 0 ≤ 1)
  exact (sym_cmul Lib.Laplace.kap ((sym_cmul (1 / 64) h1).add (sym_cmul (1 / 48) h2))).neg

/-- The scalar coefficients of `G̊_R`. -/
def cG (b : ℕ) (j : Fin 3) (i i' : Dir) (R : ℝ) (x : Dir → ℝ) : ℝ :=
  match j with
  | 0 => if i = i' then cS0 b x else 0
  | 1 => -(Lib.Laplace.kap * OmegaM i i') * (thc b x * varsig R x)
  | 2 => (if i = i' then cS2 b R x else 0) + Lib.Laplace.kap * (((OmegaM * OmegaM) i i' / 4) * (thc b x * varsig R x * esq x) -
      ((OmegaM * OmegaM) i i' / 6) * (thc b x * esq x) + (1 / 12) * (thc b x * (perpV x i * perpV x i')))

/-- The scalar coefficients of `N̊_R`. -/
def cN (b : ℕ) (j : Fin 3) (i : Dir) (R : ℝ) (x : Dir → ℝ) : ℝ :=
  match j with
  | 0 => -fderiv ℝ (cS0 b) x (Pi.single i 1)
  | 1 => -(1 / 2) * (perpV x i * cS0 b x)
  | 2 => -fderiv ℝ (cS2 b R) x (Pi.single i 1)

theorem sym_cG {b : ℕ} (hb : 1 ≤ b) (j : Fin 3) (i i' : Dir) :
    Sym lr (((2 : ℤ) : ℝ) - 4 + 2 * (j : ℕ)) 1 (fun R => cG b j i i' R.1) := by
  fin_cases j
  · have := sym_cS0 hb
    show Sym lr _ 1 fun R x => if i = i' then cS0 b x else 0
    split_ifs
    · exact this.mono lr_half (by norm_num) le_rfl
    · exact Sym.zero
  · exact (sym_cmul _ (sym_log hb)).mono lr_half (by norm_num) le_rfl
  · have h1 := ((sym_log hb).mul sym_esq).mono lr_half (by norm_num : (0 : ℝ) + 2 ≤ 2) (by omega : 1 + 0 ≤ 1)
    have h2 := ((sym_one hb).mul sym_esq).mono lr_half (by norm_num : (0 : ℝ) + 2 ≤ 2) (by omega : 0 + 0 ≤ 1)
    have h3 := ((sym_one hb).mul ((sym_perp i).mul (sym_perp i'))).mono lr_half (by norm_num : (0 : ℝ) + (1 + 1) ≤ 2)
      (by omega : 0 + (0 + 0) ≤ 1)
    have h4 : Sym lr 2 1 (fun R x => if i = i' then cS2 b R.1 x else 0) := by
      split_ifs
      · exact sym_cS2 hb
      · exact Sym.zero
    exact (h4.add (sym_cmul Lib.Laplace.kap (((sym_cmul _ h1).sub (sym_cmul _ h2)).add (sym_cmul _ h3)))).mono lr_half (by norm_num) le_rfl

theorem sym_cN {b : ℕ} (hb : 1 ≤ b) (j : Fin 3) (i : Dir) :
    Sym lr (((1 : ℤ) : ℝ) - 4 + 2 * (j : ℕ)) 1 (fun R => cN b j i R.1) := by
  fin_cases j
  · exact ((sym_cS0 hb).pd i).neg.mono lr_half (by norm_num) le_rfl
  · exact (sym_cmul _ ((sym_perp i).mul (sym_cS0 hb))).mono lr_half (by norm_num) (by omega)
  · exact ((sym_cS2 hb).pd i).neg.mono lr_half (by norm_num) le_rfl

/-- The powers of `ad_X`. -/
def Zp (X : Lie N) (j : Fin 3) : LieEnd N := adMat X ^ (j : ℕ)

theorem zf_sq (X : Lie N) (t : ℝ) : zfrak X t * zfrak X t = t ^ 2 • Zp X 2 := by
  rw [zfrak, smul_mul_smul_comm]
  show (t * t) • _ = t ^ 2 • adMat X ^ 2
  rw [pow_two, pow_two]

/-- `S̊_R` where the cutoff is one. -/
theorem Scirc_th {b : ℕ} (X : Lie N) (t R : ℝ) {x : Dir → ℝ} (h : thc b x = 1) :
    Scirc X t R x = cS0 b x • Zp X 0 + (t ^ 2 * cS2 b R x) • Zp X 2 := by
  rw [Scirc, zf_sq, cS0, cS2, h, ← Lib.Laplace.kap, show Zp X 0 = (1 : LieEnd N) from pow_zero _]
  funext α β
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Gcirc_th {b : ℕ} (X : Lie N) (t R : ℝ) (i i' : Dir) {x : Dir → ℝ} (h : thc b x = 1) :
    Gcirc X t R i i' x = ∑ j : Fin 3, t ^ (j : ℕ) • (cG b j i i' R x • Zp X j) := by
  rw [Gcirc, zf_sq, Scirc_th X t R h, Fin.sum_univ_three, ← Lib.Laplace.kap, show zfrak X t = t • Zp X 1 by
    rw [zfrak]; show _ = t • adMat X ^ 1; rw [pow_one]]
  simp only [cG, h]
  funext α β
  split_ifs <;>
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring

theorem cG_zero {b : ℕ} (hb : 1 ≤ b) (j : Fin 3) (i i' : Dir) (R : ℝ) : cG b j i i' R 0 = 0 := by
  have h : thc b 0 = 0 := thc_zero hb (by rw [norm_zero]; positivity)
  fin_cases j <;> simp [cG, cS0, cS2, h]

theorem smooth_cS0 {b : ℕ} (hb : 1 ≤ b) : ContDiff ℝ ∞ (cS0 b) := (sym_cS0 hb).smooth ⟨2, le_rfl⟩

theorem smooth_cS2 {b : ℕ} (hb : 1 ≤ b) {R : ℝ} (hR : 2 ≤ R) : ContDiff ℝ ∞ (cS2 b R) := (sym_cS2 hb).smooth ⟨R, hR⟩

theorem cN_zero {b : ℕ} (hb : 1 ≤ b) (j : Fin 3) (i : Dir) (R : ℝ) : cN b j i R 0 = 0 := by
  have h1 : (0 : ℝ) < b := by exact_mod_cast hb
  have h : ∀ᶠ x in 𝓝 (0 : Dir → ℝ), thc b x = 0 := by
    have h2 : {y : Dir → ℝ | ‖y‖ < 1 / (6 * (b : ℝ))} ∈ 𝓝 (0 : Dir → ℝ) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by show ‖(0 : Dir → ℝ)‖ < _; rw [norm_zero]; positivity)
    filter_upwards [h2] with y hy
    exact thc_zero hb (le_of_lt hy)
  have h3 : ∀ f : (Dir → ℝ) → ℝ, (∀ x, thc b x = 0 → f x = 0) → fderiv ℝ f 0 = 0 := fun f hf => by
    have : f =ᶠ[𝓝 0] fun _ => 0 := h.mono fun x hx => hf x hx
    rw [this.fderiv_eq]; exact fderiv_const_apply _
  fin_cases j
  · show -fderiv ℝ (cS0 b) 0 _ = 0
    rw [h3 _ fun x hx => by simp [cS0, hx]]; simp
  · show -(1 / 2) * (perpV 0 i * _) = 0
    simp [perpV]
  · show -fderiv ℝ (cS2 b R) 0 _ = 0
    rw [h3 _ fun x hx => by simp [cS2, hx]]; simp

/-- `N̊_R` up to the order `t³`. -/
theorem Ncirc_th {b : ℕ} (hb : 1 ≤ b) (X : Lie N) (t : ℝ) {R : ℝ} (hR : 2 ≤ R) (i : Dir) {x : Dir → ℝ}
    (h : (3 * (b : ℝ))⁻¹ < ‖x‖) : Ncirc X t R i x =
      ∑ j : Fin 3, t ^ (j : ℕ) • (cN b j i R x • Zp X j) + t ^ 3 • ((-(1 / 2) * (perpV x i * cS2 b R x)) • (Zp X 1 * Zp X 2)) := by
  have hx : thc b x = 1 := thc_one hb h.le
  have hp : posDeriv (Scirc X t R) i x =
      fderiv ℝ (cS0 b) x (Pi.single i 1) • Zp X 0 + (t ^ 2 * fderiv ℝ (cS2 b R) x (Pi.single i 1)) • Zp X 2 := by
    funext α β
    have hl : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : Dir → ℝ)) (Pi.single i 1) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Dir → ℝ)).const_add x
      rwa [one_smul] at this
    have hd : ∀ f : (Dir → ℝ) → ℝ, ContDiff ℝ ∞ f →
        HasDerivAt (fun s : ℝ => f (x + s • (Pi.single i 1 : Dir → ℝ))) (fderiv ℝ f x (Pi.single i 1)) 0 := fun f hf => by
      have h1 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (Pi.single i 1 : Dir → ℝ)) := by
        rw [zero_smul, add_zero]; exact (hf.differentiable (by simp) x).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hl
    have h1 : (fun s : ℝ => Scirc X t R (x + s • (Pi.single i 1 : Dir → ℝ)) α β) =ᶠ[𝓝 0] fun s =>
        cS0 b (x + s • (Pi.single i 1 : Dir → ℝ)) * Zp X 0 α β + t ^ 2 * cS2 b R (x + s • (Pi.single i 1 : Dir → ℝ)) * Zp X 2 α β := by
      have h2 : ContinuousAt (fun s : ℝ => ‖x + s • (Pi.single i 1 : Dir → ℝ)‖) 0 := by fun_prop
      have h3 : (3 * (b : ℝ))⁻¹ < ‖x + (0 : ℝ) • (Pi.single i 1 : Dir → ℝ)‖ := by rwa [zero_smul, add_zero]
      filter_upwards [h2.eventually (lt_mem_nhds h3)] with s hs
      rw [Scirc_th X t R (thc_one hb hs.le)]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    show deriv (fun s : ℝ => Scirc X t R (x + s • (Pi.single i 1 : Dir → ℝ)) α β) 0 = _
    rw [h1.deriv_eq]
    exact (((hd _ (smooth_cS0 hb)).mul_const _).add (((hd _ (smooth_cS2 hb hR)).const_mul _).mul_const _)).deriv
  have hZ : zfrak X t = t • Zp X 1 := by rw [zfrak]; show _ = t • adMat X ^ 1; rw [pow_one]
  have h0 : Zp X 1 * Zp X 0 = Zp X 1 := mul_one _
  rw [Ncirc, Dop2, hp, Scirc_th X t R hx, hZ, Fin.sum_univ_three, smul_mul_assoc, mul_add, mul_smul_comm, mul_smul_comm, h0]
  simp only [cN]
  funext α β
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

end YMFlow.M3.Proofs.Generator
