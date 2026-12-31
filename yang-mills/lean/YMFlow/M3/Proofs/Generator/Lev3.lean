module

public import YMFlow.M3.Proofs.Generator.Lev2

/-!
# l.generator, helper: truncated symbols and their tails as kernels at `t = 0`

The truncation `ct L · f` has small sums of absolute values, the tail `f - ct L · f` small differences; the products
with `𝒟` and with a kernel which annihilates the affine fields see only the differences of the first and the second order.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Generator

open YMFlow

variable {N : ℕ} {S S' S'' T T' T'' : Type}

/-- The functions of a kernel with types. -/
abbrev Fam (N : ℕ) (T T' : Type) : Type := T → T' → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ

/-- The functions are symbols, for one radius. -/
def Fs (ℓ e : ℝ) (c : ℕ) (f : Fam N T T') : Prop :=
  Sym (fun _ : T × T' × LieIdx N × LieIdx N => ℓ) e c fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2

/-- The truncation. -/
def tf (f : Fam N T T') (L : ℕ) : Fam N T T' := fun τ τ' α β x => ct L x * f τ τ' α β x

/-- The tail. -/
def tl' (f : Fam N T T') (L : ℕ) : Fam N T T' := fun τ τ' α β x => f τ τ' α β x - ct L x * f τ τ' α β x

theorem kk_tl (a : Lbl S T) (a' : Lbl S' T') (f : Fam N T T') (L : ℕ) : kk a a' (tl' f L) = kk a a' f - kk a a' (tf f L) := rfl

theorem off_sub (a : Lbl S T) (a' : Lbl S' T') (τ : T) (τ' : T') : ‖a.off τ - a'.off τ'‖ ≤ 1 := by
  have := norm_sub_le (a.off τ) (a'.off τ')
  linarith [a.off_le τ, a'.off_le τ']

theorem box_tr {ℓ e : ℝ} {c : ℕ} {f : Fam N T T'} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f) (he : -4 ≤ e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L τ τ' α β (w : Dir → ℝ), ‖w‖ ≤ 1 →
      ∑ z ∈ Bx L, |tf f L τ τ' α β (ptR z + w)| ≤ K * ((2 : ℝ) ^ L) ^ (e + 4 + δ) := by
  obtain ⟨K, hK, hb⟩ := h.box_abs (fun _ => hℓ) 0 (by simpa using he)
  obtain ⟨K', hK', hb'⟩ := Lg_le_rpow hℓ (c + 1) hδ
  refine ⟨K * K', by positivity, fun L τ τ' α β w hw => ?_⟩
  have hl := two_pow_pos' L
  have h1 := hb (τ, τ', α, β) w L hw
  simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at h1
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) (h1.trans ?_)
  · rw [tf, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_ct_le L _)
  · calc K * ((2 : ℝ) ^ L) ^ (e + 4) * Lg ℓ (2 ^ L) ^ (c + 1)
        ≤ K * ((2 : ℝ) ^ L) ^ (e + 4) * (K' * ((2 : ℝ) ^ L) ^ δ) := mul_le_mul_of_nonneg_left (hb' L) (by positivity)
      _ = _ := by rw [Real.rpow_add hl (e + 4) δ]; ring

theorem tf_zero (f : Fam N T T') (L : ℕ) (τ : T) (τ' : T') (α β : LieIdx N) {w : Dir → ℝ} (hw : ‖w‖ ≤ 1) {z : Pt ℤ}
    (hz : z ∉ Bx L) : tf f L τ τ' α β (ptR z + w) = 0 := by
  rw [tf, ct_zero (le_of_not_ge fun h => hz (mem_Bx_of hw h)), zero_mul]

/-- Sums over the labels around a point. -/
theorem sum_lbl {Q : Type} [Fintype Q] (a' : Lbl S' Q) (f : Fam N T T') (L : ℕ) (b0 : Pt ℤ) (σ : ℤˣ) {u : S' → ℝ} (τ : Q → T)
    (τ' : Q → T') (α β : LieIdx N) (w : Q → Dir → ℝ) (hw : ∀ t, ‖w t‖ ≤ 1)
    (hu : ∀ z t, u (a'.mk' (b0 + (σ : ℤ) • z) t) = |tf f L (τ t) (τ' t) α β (ptR z + w t)|) :
    (Summable u) ∧ ∑' s', u s' = ∑ t, ∑ z ∈ Bx L, |tf f L (τ t) (τ' t) α β (ptR z + w t)| := by
  have hσ : (σ : ℤ) * σ = 1 := Int.units_coe_mul_self σ
  let E : Pt ℤ × Q ≃ S' := (Equiv.prodCongr (⟨fun z => b0 + (σ : ℤ) • z, fun z => (σ : ℤ) • (z - b0),
    fun z => by dsimp only; rw [add_sub_cancel_left, smul_smul, hσ, one_smul],
    fun z => by dsimp only; rw [smul_smul, hσ, one_smul, add_sub_cancel]⟩ : Pt ℤ ≃ Pt ℤ) (Equiv.refl Q)).trans a'.eq.symm
  have h0 : ∀ p ∉ Bx L ×ˢ (Finset.univ : Finset Q), (u ∘ E) p = 0 := fun p hp => by
    have : p.1 ∉ Bx L := fun h => hp (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
    show u (a'.mk' (b0 + (σ : ℤ) • p.1) p.2) = 0
    rw [hu, tf_zero f L _ _ α β (hw _) this, abs_zero]
  refine ⟨E.summable_iff.1 (summable_of_ne_finset_zero h0), ?_⟩
  rw [← E.tsum_eq]
  refine (tsum_eq_sum h0).trans ?_
  rw [Finset.sum_product_right]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => hu z t

theorem l1r_tf [Fintype T'] (a : Lbl S T) (a' : Lbl S' T') {ℓ e : ℝ} {c : ℕ} {f : Fam N T T'} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f)
    (he : -4 ≤ e) {δ : ℝ} (hδ : 0 < δ) : L1r (e + 4 + δ) fun L => kk a a' (tf f L) := by
  obtain ⟨K, hK, hb⟩ := box_tr hℓ h he hδ
  refine ⟨Fintype.card T' * K, by positivity, fun L s α β => ?_⟩
  obtain ⟨h1, h2⟩ := sum_lbl (u := fun s' => |kk a a' (tf f L) s s' α β|) a' f L (a.eq s).1 (-1) (fun _ => a.ty s) id α β
    (fun t => a.off (a.ty s) - a'.off t) (fun t => off_sub a a' _ _) fun z t => by
      show |tf f L (a.ty s) (a'.ty _) α β (a.pos s - a'.pos _)| = _
      rw [a'.ty_mk, a'.pos_mk]
      congr 2
      unfold Lbl.pos
      funext i
      simp [ptR, Lbl.ty]
      ring
  refine ⟨h1, ?_⟩
  rw [h2]
  refine (Finset.sum_le_sum fun t _ => hb L _ _ α β _ (off_sub a a' _ _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem l1c_tf [Fintype T] (a : Lbl S T) (a' : Lbl S' T') {ℓ e : ℝ} {c : ℕ} {f : Fam N T T'} (hℓ : 1 / 2 ≤ ℓ) (h : Fs ℓ e c f)
    (he : -4 ≤ e) {δ : ℝ} (hδ : 0 < δ) : L1c (e + 4 + δ) fun L => kk a a' (tf f L) := by
  obtain ⟨K, hK, hb⟩ := box_tr hℓ h he hδ
  refine ⟨Fintype.card T * K, by positivity, fun L s' α β => ?_⟩
  obtain ⟨h1, h2⟩ := sum_lbl (u := fun s => |kk a a' (tf f L) s s' α β|) a f L (a'.eq s').1 1 id (fun _ => a'.ty s') α β
    (fun t => a.off t - a'.off (a'.ty s')) (fun t => off_sub a a' _ _) fun z t => by
      show |tf f L (a.ty _) (a'.ty s') α β (a.pos _ - a'.pos s')| = _
      rw [a.ty_mk, a.pos_mk]
      congr 2
      unfold Lbl.pos
      funext i
      simp [ptR, Lbl.ty]
      ring
  refine ⟨h1, ?_⟩
  rw [h2]
  refine (Finset.sum_le_sum fun t _ => hb L _ _ α β _ (off_sub a a' _ _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end YMFlow.M3.Proofs.Generator
