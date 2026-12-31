module

public import YMFlow.Lib.Torus.PJ3

/-!
# x.blocksymbols: orders of uniformly bounded families of symbols

`OS e n p F` (library, l.slope) says that the derivatives of order `|α| ≤ n` of the family `F` are `O(⟨k⟩^{p-|α|})` on the box.
With the weight `e = 1` every order says the same: the derivatives are bounded (`os_one_shift`). Such a family has every
order `≤ 0` for any weight (`os_lift`), order `1` when it vanishes at `k = 0` (`os_van1`), and order `2` when its first
derivatives vanish there too (`os_van2`). The adjoint symbol has the same order (`os_ct`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.Lib.Torus
open scoped ContDiff Matrix

variable {ι κ Λ : Type} [Fintype ι] [Fintype κ] {e : Λ → ℝ}

/-- The weight `1`. -/
abbrev one1 (Λ : Type) : Λ → ℝ := fun _ => 1

theorem eok_one : EOk (one1 Λ) := fun _ => ⟨one_pos, le_rfl⟩

theorem one_le_jw1 (k : Dir → ℝ) : 1 ≤ jw 1 k := by
  rw [jw, Real.one_le_sqrt]
  have : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem jw1_zpow_le (p q : ℤ) {k : Dir → ℝ} (hk : k ∈ kbox) :
    jw 1 k ^ p ≤ 9 ^ (p - q).natAbs * jw 1 k ^ q := by
  have h1 := one_le_jw1 k
  have h0 : 0 < jw 1 k := by linarith
  have e : jw 1 k ^ p = jw 1 k ^ (p - q) * jw 1 k ^ q := by rw [← zpow_add₀ h0.ne']; congr 1; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (zpow_pos h0 _).le
  calc jw 1 k ^ (p - q) ≤ jw 1 k ^ (((p - q).natAbs : ℕ) : ℤ) := zpow_le_zpow_right₀ h1 (by omega)
    _ = jw 1 k ^ (p - q).natAbs := zpow_natCast _ _
    _ ≤ 9 ^ (p - q).natAbs := pow_le_pow_left₀ h0.le (jw_le one_pos le_rfl hk) _

theorem os_one_shift {n : ℕ} {p : ℤ} (q : ℤ) {F : Λ → MF ι κ} (h : OS (one1 Λ) n p F) : OS (one1 Λ) n q F := by
  have h0 : ∀ {n : ℕ} {p q : ℤ} {F : Λ → MF ι κ}, OS (one1 Λ) n p F → Ord0 (one1 Λ) q F := by
    intro n p q F h
    obtain ⟨C, hC0, hC⟩ := h.zero.nonneg eok_one
    refine ⟨C * 9 ^ (p - q).natAbs, fun l k hk => (hC l k hk).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (jw1_zpow_le p q hk) hC0
  induction n generalizing p q F with
  | zero => exact ⟨h.1, h0 h⟩
  | succ n ih => exact OS.mk' ⟨h.1, h0 h⟩ fun j => ih _ (h.deriv j)

theorem os_lift (he : EOk e) {n : ℕ} {p q : ℤ} (hq : q ≤ 0) {F : Λ → MF ι κ} (h : OS (one1 Λ) n p F) :
    OS e n q F := by
  have h0 : ∀ {n : ℕ} {p q : ℤ} {F : Λ → MF ι κ}, q ≤ 0 → OS (one1 Λ) n p F → Ord0 e q F := by
    intro n p q F hq h
    obtain ⟨C, hC0, hC⟩ := (os_one_shift 0 h).zero.nonneg eok_one
    refine ⟨C * 9 ^ (0 - q), fun l k hk => (hC l k hk).trans ?_⟩
    rw [mul_assoc, zpow_zero]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have := jw_zpow_le (he l).1 (he l).2 hk hq
    rwa [zpow_zero] at this
  induction n generalizing p q F with
  | zero => exact ⟨h.1, h0 hq h⟩
  | succ n ih => exact OS.mk' ⟨h.1, h0 hq h⟩ fun j => ih (by omega) (h.deriv j)

/-- A uniform bound of a family of order `n ≥ 0` with the weight `1`. -/
theorem os_one_bound {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : OS (one1 Λ) n p F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l, ∀ k ∈ kbox, YMFlow.Lib.Misc.mb (F l k) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := (os_one_shift 0 h).zero.nonneg eok_one
  exact ⟨C, hC0, fun l k hk => by simpa using hC l k hk⟩

theorem os_van1 (he : EOk e) {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : OS (one1 Λ) (n + 1) p F)
    (h0 : ∀ l, F l 0 = 0) : OS e n 1 F := by
  have hb := (os_bdd1 he h.1 (os_lift he le_rfl h).zero fun j => (os_lift he le_rfl (h.deriv j)).zero).2
  simp only [h0, sub_zero] at hb
  cases n with
  | zero => exact hb.toZero
  | succ n => exact OS.mk' hb.toZero fun j => by simpa using os_lift he le_rfl (h.deriv j).pred

/-- The mean value inequality from the origin with a linear bound of the derivative. -/
theorem quad_le {f : (Dir → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ j, ∀ k ∈ kbox, ‖dd f j k‖ ≤ C * ‖k‖) {k : Dir → ℝ} (hk : k ∈ kbox) :
    ‖f k - f 0‖ ≤ 4 * C * ‖k‖ ^ 2 := by
  have hsub : ∀ x ∈ Metric.closedBall (0 : Dir → ℝ) ‖k‖, x ∈ kbox ∧ ‖x‖ ≤ ‖k‖ := by
    intro x hx
    have hx' : ‖x‖ ≤ ‖k‖ := by simpa using hx
    have hkp : ‖k‖ ≤ Real.pi := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun i => by
      rw [Real.norm_eq_abs]; exact kbox_abs hk i
    have h : ∀ i, |x i| ≤ Real.pi := fun i => by
      rw [← Real.norm_eq_abs]; exact ((norm_le_pi_norm x i).trans hx').trans hkp
    exact ⟨⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩, hx'⟩
  have hb : ∀ x ∈ Metric.closedBall (0 : Dir → ℝ) ‖k‖, ‖fderiv ℝ f x‖ ≤ 4 * (C * ‖k‖) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hsub x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = ∑ j, v j • (Pi.single j 1 : Dir → ℝ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖fderiv ℝ f x (v j • Pi.single j 1)‖ ≤ ∑ _j : Dir, ‖v‖ * (C * ‖k‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [map_smul, norm_smul]
          exact mul_le_mul (norm_le_pi_norm v j)
            ((hC j x hx1).trans (mul_le_mul_of_nonneg_left hx2 hC0)) (norm_nonneg _) (norm_nonneg _)
      _ = 4 * (C * ‖k‖) * ‖v‖ := by simp; ring
  have h := (convex_closedBall (0 : Dir → ℝ) ‖k‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.differentiable (by simp) x) hb (Metric.mem_closedBall_self (norm_nonneg k))
    (by simp : k ∈ Metric.closedBall (0 : Dir → ℝ) ‖k‖)
  rw [sub_zero] at h
  exact h.trans (le_of_eq (by ring))

theorem os_van2 (he : EOk e) {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : OS (one1 Λ) (n + 2) p F)
    (h0 : ∀ l, F l 0 = 0) (h1 : ∀ l j, momDeriv (F l) j 0 = 0) : OS e n 2 F := by
  have hd : ∀ j, OS e n 1 fun l => momDeriv (F l) j := fun j => os_van1 he (h.deriv j) fun l => h1 l j
  have hz : Ord0 e 2 F := by
    refine ord0_of_entries fun a b => ?_
    have hd1 : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ l, ∀ k ∈ kbox, ‖dd (fun k => F l k a b) j k‖ ≤ C * ‖k‖ := by
      intro j
      have hdd : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ l, ∀ k ∈ kbox, ‖dd (dd (fun k => F l k a b) j) i k‖ ≤ C := by
        intro i
        obtain ⟨C, hC0, hC⟩ := os_one_bound ((h.deriv j).deriv i)
        refine ⟨C, hC0, fun l k hk => ?_⟩
        rw [← momDeriv2_eq_dd (h.1 l)]
        exact (YMFlow.Lib.Misc.entry_le_mb _ a b).trans (hC l k hk)
      choose C hC0 hC using hdd
      refine ⟨4 * ∑ i, C i, by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hC0 i; positivity,
        fun l k hk => ?_⟩
      have hz : dd (fun k => F l k a b) j 0 = 0 := by
        rw [← momDeriv_eq_dd (h.1 l), h1 l j]; rfl
      have := sub_zero_le (contDiff_dd (h.1 l a b) j) (C := ∑ i, C i) (fun i k hk => (hC i l k hk).trans
        (Finset.single_le_sum (f := C) (fun i _ => hC0 i) (Finset.mem_univ i))) hk
      rwa [hz, sub_zero] at this
    choose C hC0 hC using hd1
    have hS := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hC0 i
    refine ⟨4 * ∑ j, C j, fun l k hk => ?_⟩
    have := quad_le (h.1 l a b) hS (fun j k hk => (hC j l k hk).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun i _ => hC0 i) (Finset.mem_univ j)) (norm_nonneg k))) hk
    rw [h0 l, Matrix.zero_apply, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg k) ((YMFlow.Lib.Resolvent.norm_le_kEuc k).trans (kEuc_le_jw _ _)) 2
  cases n with
  | zero => exact ⟨h.1, hz⟩
  | succ n => exact OS.mk' ⟨h.1, hz⟩ fun j => by simpa using (hd j).pred

/-! ## Adjoints and multiples -/

/-- A real-linear map of the entries, followed by the transposition. -/
def mapT (φ : ℂ →L[ℝ] ℂ) (M : Matrix ι κ ℂ) : Matrix κ ι ℂ := Matrix.of fun i j => φ (M j i)

omit [Fintype ι] [Fintype κ] in
theorem sm_mapT (φ : ℂ →L[ℝ] ℂ) {f : MF ι κ} (hf : Sm f) : Sm fun k => mapT φ (f k) := fun i j =>
  φ.contDiff.comp (hf j i)

omit [Fintype ι] [Fintype κ] in
theorem momDeriv_mapT (φ : ℂ →L[ℝ] ℂ) {f : MF ι κ} (hf : Sm f) (j : Dir) :
    momDeriv (fun k => mapT φ (f k)) j = fun k => mapT φ (momDeriv f j k) := by
  funext k; ext a b
  exact (φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hf.hd j k b a)).deriv

theorem mb_mapT (φ : ℂ →L[ℝ] ℂ) (M : Matrix ι κ ℂ) :
    YMFlow.Lib.Misc.mb (mapT φ M) ≤ ‖φ‖ * YMFlow.Lib.Misc.mb M := by
  simp only [YMFlow.Lib.Misc.mb, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => φ.le_opNorm _

/-- Such maps preserve the order. -/
theorem os_mapT (φ : ℂ →L[ℝ] ℂ) {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : OS e n p F) :
    OS e n p fun l k => mapT φ (F l k) := by
  have h0 : ∀ {n : ℕ} {p : ℤ} {F : Λ → MF ι κ}, OS e n p F → Ord0 e p fun l k => mapT φ (F l k) := by
    intro n p F h
    obtain ⟨C, hC⟩ := h.zero
    exact ⟨‖φ‖ * C, fun l k hk => (mb_mapT φ _).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC l k hk) (norm_nonneg _))⟩
  induction n generalizing p F with
  | zero => exact ⟨fun l => sm_mapT φ (h.1 l), h0 h⟩
  | succ n ih =>
    refine OS.mk' ⟨fun l => sm_mapT φ (h.1 l), h0 h⟩ fun j => ?_
    have := ih (h.deriv j)
    simpa only [momDeriv_mapT φ (h.1 _)] using this

/-- The adjoint symbol has the same order. -/
theorem os_ct {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} (h : OS e n p F) : OS e n p fun l k => (F l k)ᴴ :=
  os_mapT Complex.conjCLE.toContinuousLinearMap h

/-- Multiples with bounded coefficients depending on the parameter. -/
theorem os_smulb (he : EOk e) [DecidableEq ι] {n : ℕ} {p : ℤ} {F : Λ → MF ι κ} {r : Λ → ℝ} {B : ℝ}
    (hr : ∀ l, |r l| ≤ B) (h : OS e n p F) : OS e n p fun l k => ((r l : ℝ) : ℂ) • F l k := by
  have hc : OS e n 0 fun l (_ : Dir → ℝ) => ((r l : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) :=
    OS.const (e := e) (fun l => ((r l : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
      (B := B * YMFlow.Lib.Misc.mb (1 : Matrix ι ι ℂ)) (fun l => by
        rw [mN_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hr l) (YMFlow.Lib.Misc.mb_nonneg _)) n
  have := hc.mul he h
  rw [zero_add] at this
  exact this.congr fun l k => by rw [Matrix.smul_mul, Matrix.one_mul]

end YMFlow.M2.Proofs.BlockSymbols
