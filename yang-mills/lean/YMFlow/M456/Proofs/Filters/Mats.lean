module

public import YMFlow.M456.Proofs.Filters.Sections
public import YMFlow.M456.Proofs.Filters.Kernel
public import YMFlow.M456.Proofs.Filters.KFacts
public import YMFlow.Lib.Taylor.Taylor03

/-!
# x.filters: the operator `𝒦𝔮 = K_m𝔮 + 𝔮K_m` as a kernel

On matrices indexed by pairs of (link, basis element) (13:174), `𝒦 = K ⊗ 1 + 1 ⊗ K` is the kernel `calKk K`
on the pairs: two copies of `K ⊗ 1` (`kJ`), composed with the bijections `(x,y) ↦ (x.1,(x.2,y))` and
`(x,y) ↦ (y.1,(y.2,x))`. On the absolutely summable matrices it is `calK`, and so are the
polynomials (`polyCalK`). Its rows, weighted columns and finite sections come from those of `K`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal

namespace YMFlow.M456.Proofs.Filters

variable {N : ℕ}

/-- `(x,y) ↦ (x.1, (x.2, y))`: `K` acting on the first link. -/
def eL : (Lib.Taylor.Slot N × Lib.Taylor.Slot N) ≃ Link ℤ × (LieIdx N × Lib.Taylor.Slot N) where
  toFun a := (a.1.1, (a.1.2, a.2))
  invFun b := ((b.1, b.2.1), b.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(x,y) ↦ (y.1, (y.2, x))`: `K` acting on the second link. -/
def eR : (Lib.Taylor.Slot N × Lib.Taylor.Slot N) ≃ Link ℤ × (LieIdx N × Lib.Taylor.Slot N) where
  toFun a := (a.2.1, (a.2.2, a.1))
  invFun b := (b.2.2, (b.1, b.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The kernel of `𝒦` on the pairs. -/
def calKk (K : Kern) : Lib.Taylor.Slot N × Lib.Taylor.Slot N → Lib.Taylor.Slot N × Lib.Taylor.Slot N → ℝ :=
  (fun a b => kJ K (eL a) (eL b)) + (fun a b => kJ K (eR a) (eR b))

/-- The matrix as a function of the pairs. -/
def toPairs (q : LMat N) : Lib.Taylor.Slot N × Lib.Taylor.Slot N → ℝ := fun xy => q xy.1 xy.2

theorem toPairs_injective : Function.Injective (toPairs (N := N)) := fun q q' h => by
  funext x y; exact congrFun h (x, y)

/-! ## Collapsing sums over `K ⊗ 1` -/

variable {J : Type} [DecidableEq J]

theorem kJ_support (K : Kern) (a : Link ℤ × J) {α : Type} [AddCommMonoid α] (F : Link ℤ × J → α)
    (G : ℝ → α → α) (hG : ∀ x, G 0 x = 0) :
    Function.support (fun b => G (kJ K a b) (F b)) ⊆ Set.range (fun f : Link ℤ => (f, a.2)) := by
  intro b hb
  by_contra hn
  refine hb ?_
  have : a.2 ≠ b.2 := fun h => hn ⟨b.1, by rw [h]⟩
  simp only [kJ, if_neg this, hG]

theorem tsum_kJ_row (K : Kern) (a : Link ℤ × J) (F : Link ℤ × J → ℝ≥0∞) :
    ∑' b, ‖kJ K a b‖ₑ * F b = ∑' f, ‖K a.1 f‖ₑ * F (f, a.2) := by
  rw [← (show Function.Injective (fun f : Link ℤ => (f, a.2)) from fun f f' h => by
    simpa using congrArg Prod.fst h).tsum_eq (kJ_support K a F (fun x y => ‖x‖ₑ * y) fun _ => by simp)]
  exact tsum_congr fun f => by simp [kJ]

theorem tsum_kJ_col (K : Kern) (b : Link ℤ × J) (F : Link ℤ × J → ℝ≥0∞) :
    ∑' a, F a * ‖kJ K a b‖ₑ = ∑' f, F (f, b.2) * ‖K f b.1‖ₑ := by
  have hsupp : Function.support (fun a => F a * ‖kJ K a b‖ₑ) ⊆ Set.range (fun f : Link ℤ => (f, b.2)) := by
    intro a ha
    by_contra hn
    refine ha ?_
    have : a.2 ≠ b.2 := fun h => hn ⟨a.1, by rw [← h]⟩
    simp [kJ, if_neg this]
  rw [← (show Function.Injective (fun f : Link ℤ => (f, b.2)) from fun f f' h => by
    simpa using congrArg Prod.fst h).tsum_eq hsupp]
  exact tsum_congr fun f => by simp [kJ]

theorem tsum_kJ_real (K : Kern) (a : Link ℤ × J) (F : Link ℤ × J → ℝ) :
    ∑' b, kJ K a b * F b = ∑' f, K a.1 f * F (f, a.2) := by
  rw [← (show Function.Injective (fun f : Link ℤ => (f, a.2)) from fun f f' h => by
    simpa using congrArg Prod.fst h).tsum_eq (kJ_support K a F (fun x y => x * y) fun _ => by simp)]
  exact tsum_congr fun f => by simp [kJ]

/-! ## Rows, columns, sections -/

variable {K : Kern} {S : ℝ}

theorem calKk_symm (h : SchurK K S) (a b : Lib.Taylor.Slot N × Lib.Taylor.Slot N) : calKk K a b = calKk K b a := by
  simp only [calKk, Pi.add_apply, kJ]
  congr 1
  · split_ifs with h1 h2 h2
    · exact h.symm _ _
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  · split_ifs with h1 h2 h2
    · exact h.symm _ _
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

theorem calKk_row (h : SchurK K S) (a : Lib.Taylor.Slot N × Lib.Taylor.Slot N) :
    ∑' b, ‖calKk K a b‖ₑ ≤ ENNReal.ofReal (2 * S) := by
  have hL : ∑' b, ‖kJ K (eL a) (eL b)‖ₑ ≤ ENNReal.ofReal S := by
    rw [← (eL (N := N)).symm.tsum_eq]
    simp only [Equiv.apply_symm_apply]
    have := tsum_kJ_row K (eL a) (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; exact h.row _
  have hR : ∑' b, ‖kJ K (eR a) (eR b)‖ₑ ≤ ENNReal.ofReal S := by
    rw [← (eR (N := N)).symm.tsum_eq]
    simp only [Equiv.apply_symm_apply]
    have := tsum_kJ_row K (eR a) (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; exact h.row _
  calc ∑' b, ‖calKk K a b‖ₑ ≤ ∑' b, (‖kJ K (eL a) (eL b)‖ₑ + ‖kJ K (eR a) (eR b)‖ₑ) :=
        ENNReal.tsum_le_tsum fun b => enorm_add_le _ _
    _ = ∑' b, ‖kJ K (eL a) (eL b)‖ₑ + ∑' b, ‖kJ K (eR a) (eR b)‖ₑ := ENNReal.tsum_add
    _ ≤ ENNReal.ofReal S + ENNReal.ofReal S := add_le_add hL hR
    _ = ENNReal.ofReal (2 * S) := by rw [← ENNReal.ofReal_add h.pos.le h.pos.le, two_mul]

theorem calKk_kbound (h : SchurK K S) : KBound (calKk (N := N) K) (2 * S) where
  entry a b := entry_le_of_enorm (by linarith [h.pos]) (calKk_row h a) b
  col b := by
    calc ∑' a, ‖calKk K a b‖ₑ = ∑' a, ‖calKk K b a‖ₑ := tsum_congr fun a => by rw [calKk_symm h]
      _ ≤ _ := calKk_row h b

theorem calKk_psd (h : SecPSD K) : SecPSD (calKk (N := N) K) :=
  ((SecPSD.tensor h).comp eL).add ((SecPSD.tensor h).comp eR)

theorem calKk_bd {L : ℝ} (h : SecBd K L) : SecBd (calKk (N := N) K) (2 * L) :=
  ((SecBd.tensor h).comp eL).add ((SecBd.tensor h).comp eR)

/-- The weighted columns of `𝒦`, with the weight `exp(ν max(d(x), d(y)))`. -/
theorem calKk_wcol {ν M : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) (z : Pt ℤ)
    (hcol : ∀ f, ∑' e, ENNReal.ofReal (Real.exp (ν * ldist e f)) * ‖K e f‖ₑ ≤ ENNReal.ofReal M)
    (b : Lib.Taylor.Slot N × Lib.Taylor.Slot N) :
    ∑' a, ENNReal.ofReal (Real.exp (ν * max (pdist a.1.1.1 z) (pdist a.2.1.1 z))) * ‖calKk K a b‖ₑ ≤
      ENNReal.ofReal (2 * M) * ENNReal.ofReal (Real.exp (ν * max (pdist b.1.1.1 z) (pdist b.2.1.1 z))) := by
  set w : Lib.Taylor.Slot N × Lib.Taylor.Slot N → ℝ≥0∞ := fun a => ENNReal.ofReal (Real.exp (ν * max (pdist a.1.1.1 z) (pdist a.2.1.1 z)))
  have hwt : ∀ (g : Link ℤ) (f : Link ℤ) (y : Lib.Taylor.Slot N), (pdist g.1 z : ℝ) ≤ ldist g f + pdist f.1 z := by
    intro g f _
    have := pdist_triangle g.1 f.1 z
    simp only [ldist]; exact_mod_cast this
  have hL : ∑' a, w a * ‖kJ K (eL a) (eL b)‖ₑ ≤ ENNReal.ofReal M * w b := by
    rw [← (eL (N := N)).symm.tsum_eq]
    simp only [Equiv.apply_symm_apply]
    rw [tsum_kJ_col K (eL b) (fun a' => w (eL.symm a'))]
    calc ∑' f, w (eL.symm (f, (eL b).2)) * ‖K f (eL b).1‖ₑ
        ≤ ∑' f, w b * (ENNReal.ofReal (Real.exp (ν * ldist f b.1.1)) * ‖K f b.1.1‖ₑ) := by
          refine ENNReal.tsum_le_tsum fun f => ?_
          rw [← mul_assoc]
          gcongr ?_ * _
          simp only [w, eL, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have := hwt f b.1.1 b.2
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ hν
          have hd : (0 : ℝ) ≤ ldist f b.1.1 := Nat.cast_nonneg _
          push_cast
          exact max_le (by linarith [le_max_left (pdist b.1.1.1 z : ℝ) (pdist b.2.1.1 z)])
            (by linarith [le_max_right (pdist b.1.1.1 z : ℝ) (pdist b.2.1.1 z)])
      _ = w b * ∑' f, ENNReal.ofReal (Real.exp (ν * ldist f b.1.1)) * ‖K f b.1.1‖ₑ := ENNReal.tsum_mul_left
      _ ≤ w b * ENNReal.ofReal M := by gcongr; exact hcol _
      _ = ENNReal.ofReal M * w b := mul_comm _ _
  have hR : ∑' a, w a * ‖kJ K (eR a) (eR b)‖ₑ ≤ ENNReal.ofReal M * w b := by
    rw [← (eR (N := N)).symm.tsum_eq]
    simp only [Equiv.apply_symm_apply]
    rw [tsum_kJ_col K (eR b) (fun a' => w (eR.symm a'))]
    calc ∑' f, w (eR.symm (f, (eR b).2)) * ‖K f (eR b).1‖ₑ
        ≤ ∑' f, w b * (ENNReal.ofReal (Real.exp (ν * ldist f b.2.1)) * ‖K f b.2.1‖ₑ) := by
          refine ENNReal.tsum_le_tsum fun f => ?_
          rw [← mul_assoc]
          gcongr ?_ * _
          simp only [w, eR, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have := hwt f b.2.1 b.1
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ hν
          have hd : (0 : ℝ) ≤ ldist f b.2.1 := Nat.cast_nonneg _
          push_cast
          exact max_le (by linarith [le_max_left (pdist b.1.1.1 z : ℝ) (pdist b.2.1.1 z)])
            (by linarith [le_max_right (pdist b.1.1.1 z : ℝ) (pdist b.2.1.1 z)])
      _ = w b * ∑' f, ENNReal.ofReal (Real.exp (ν * ldist f b.2.1)) * ‖K f b.2.1‖ₑ := ENNReal.tsum_mul_left
      _ ≤ w b * ENNReal.ofReal M := by gcongr; exact hcol _
      _ = ENNReal.ofReal M * w b := mul_comm _ _
  calc ∑' a, w a * ‖calKk K a b‖ₑ
      ≤ ∑' a, (w a * ‖kJ K (eL a) (eL b)‖ₑ + w a * ‖kJ K (eR a) (eR b)‖ₑ) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [← mul_add]; gcongr; exact enorm_add_le _ _
    _ = ∑' a, w a * ‖kJ K (eL a) (eL b)‖ₑ + ∑' a, w a * ‖kJ K (eR a) (eR b)‖ₑ := ENNReal.tsum_add
    _ ≤ ENNReal.ofReal M * w b + ENNReal.ofReal M * w b := add_le_add hL hR
    _ = ENNReal.ofReal (2 * M) * w b := by
        rw [← add_mul, ← ENNReal.ofReal_add hM hM, two_mul]

/-! ## `𝒦` is `calK` on the summable matrices -/

theorem calK_eq_kact (h : SchurK K S) {q : LMat N} (hq : toPairs q ∈ L1sub (Lib.Taylor.Slot N × Lib.Taylor.Slot N) ℝ) :
    toPairs (calK K q) = kact (calKk K) (toPairs q) := by
  have hk := calKk_kbound (N := N) h
  funext xy
  obtain ⟨x, y⟩ := xy
  have hsL : Summable fun b => kJ K (eL (x, y)) (eL b) * toPairs q b := by
    refine Summable.of_norm_bounded (hq.mul_left S) fun b => ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    simp only [kJ]; split_ifs
    · exact entry_le_of_enorm h.pos.le (h.row _) _
    · simp [h.pos.le]
  have hsR : Summable fun b => kJ K (eR (x, y)) (eR b) * toPairs q b := by
    refine Summable.of_norm_bounded (hq.mul_left S) fun b => ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    simp only [kJ]; split_ifs
    · exact entry_le_of_enorm h.pos.le (h.row _) _
    · simp [h.pos.le]
  simp only [kact, calKk, Pi.add_apply, smul_eq_mul, add_mul]
  rw [hsL.tsum_add hsR]
  simp only [toPairs, calK]
  congr 1
  · rw [← (eL (N := N)).symm.tsum_eq]
    simp only [Equiv.apply_symm_apply]
    rw [tsum_kJ_real K (eL (x, y)) (fun b' => q (eL.symm b').1 (eL.symm b').2)]
    rfl
  · rw [← (eR (N := N)).symm.tsum_eq]
    simp only [Equiv.apply_symm_apply]
    rw [tsum_kJ_real K (eR (x, y)) (fun b' => q (eR.symm b').1 (eR.symm b').2)]
    exact tsum_congr fun f => by
      show q x (f, y.2) * K f y.1 = K y.1 f * q x (f, y.2)
      rw [h.symm]; ring

theorem toPairs_iterate (h : SchurK K S) {q : LMat N} (hq : toPairs q ∈ L1sub (Lib.Taylor.Slot N × Lib.Taylor.Slot N) ℝ) (n : ℕ) :
    toPairs ((calK K)^[n] q) = (kact (calKk K))^[n] (toPairs q) := by
  have hk := calKk_kbound (N := N) h
  have hmem : ∀ n, (kact (calKk K))^[n] (toPairs q) ∈ L1sub (Lib.Taylor.Slot N × Lib.Taylor.Slot N) ℝ := fun n => by
    induction n with
    | zero => exact hq
    | succ n ih2 => rw [Function.iterate_succ_apply']; exact hk.kact_mem ih2
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    refine calK_eq_kact h ?_
    rw [ih]
    exact hmem n

theorem toPairs_polyCalK (h : SchurK K S) {q : LMat N} (hq : toPairs q ∈ L1sub (Lib.Taylor.Slot N × Lib.Taylor.Slot N) ℝ) (P : ℝ[X]) :
    toPairs (polyCalK K P q) = polyApply P (kact (calKk K)) (toPairs q) := by
  funext xy
  simp only [polyCalK, polyApply, toPairs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := congrFun (toPairs_iterate h hq n) xy
  simp only [toPairs] at this
  rw [this]

/-- `𝒦 ψ(𝒦) 𝔮 = 𝔮 - χ(𝒦) 𝔮` on the summable matrices (13:178). -/
theorem calK_identity (h : SchurK K S) {q : LMat N} (hq : toPairs q ∈ L1sub (Lib.Taylor.Slot N × Lib.Taylor.Slot N) ℝ) {ψ χ : ℝ[X]}
    (hX : X * ψ = 1 - χ) : calK K (polyCalK K ψ q) = q - polyCalK K χ q := by
  have hk := calKk_kbound (N := N) h
  apply toPairs_injective
  have hm : toPairs (polyCalK K ψ q) ∈ L1sub (Lib.Taylor.Slot N × Lib.Taylor.Slot N) ℝ := by
    rw [toPairs_polyCalK h hq]; exact hk.polyApply_mem ψ hq
  rw [calK_eq_kact h hm, toPairs_polyCalK h hq, hk.identity hX hq]
  funext xy
  simp only [toPairs, Pi.sub_apply]
  rw [← toPairs_polyCalK h hq χ]
  rfl

end YMFlow.M456.Proofs.Filters
