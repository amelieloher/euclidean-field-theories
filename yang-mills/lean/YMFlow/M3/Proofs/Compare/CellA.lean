module

public import YMFlow.M3.Proofs.Compare.Kap
public import YMFlow.Lib.Ward.RL1
public import YMFlow.Lib.Ward.PK4

/-!
# l.compare: the kernels `𝒟` and `𝓘₀` at `t = 0` (Step 4)

At `t = 0` the kernel `𝒟` is the difference of the values at the two ends of a link (`dK_zero`), and `𝓘₀` is the identity of the colours
(`i0_sum`). So `Σ_x (e - x)_i 𝒟⁰(e,x)u = -|e|δ_{i,dir e}u` (`dK_sum`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- The end of a joint link, a fine point. -/
@[expose] def jT (b : ℕ) : JLink → Pt ℤ := Sum.elim (fun e => e.tgt) fun e => coarseZ b e.tgt
/-- The beginning of a joint link. -/
@[expose] def jS (b : ℕ) : JLink → Pt ℤ := Sum.elim (fun e => e.1) fun e => coarseZ b e.1

theorem jT_ne {b : ℕ} (hb : 0 < b) (e : JLink) : jT b e ≠ jS b e := by
  have h : ∀ e : Link ℤ, e.tgt ≠ e.1 := fun e q => Lib.Misc.unit_ne_zero e.2 (add_eq_left.1 q)
  rcases e with e | e
  · exact h e
  · exact fun q => h e (Lib.LatticeSym.coarseZ_inj hb q)

/-- The two ends differ by the link. -/
theorem jT_sub {b : ℕ} (hb : 0 < b) (e : JLink) (i : Dir) :
    (finePtSites b).pos (jT b e) i - (finePtSites b).pos (jS b e) i = jlen b e * if jdir e = i then 1 else 0 := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hu : ∀ j : Dir, ((unit j : Pt ℤ) i : ℝ) = if j = i then 1 else 0 := fun j => by
    by_cases h : j = i
    · subst h; simp [unit]
    · simp [unit, h, Ne.symm h]
  rcases e with e | e
  · show (b : ℝ)⁻¹ * ((e.1 i + (unit e.2 : Pt ℤ) i : ℤ) : ℝ) - (b : ℝ)⁻¹ * (e.1 i : ℝ) = (b : ℝ)⁻¹ * if e.2 = i then 1 else 0
    rw [← hu e.2]; push_cast; ring
  · show (b : ℝ)⁻¹ * (((b : ℤ) * (e.1 i + (unit e.2 : Pt ℤ) i) : ℤ) : ℝ) - (b : ℝ)⁻¹ * (((b : ℤ) * e.1 i : ℤ) : ℝ) = 1 * if e.2 = i then 1 else 0
    rw [← hu e.2]; push_cast; field_simp; ring

section Zero

variable {ε : ℝ} (K : Construction N ε) (X : Lie N)

theorem jointD_zero (e : JLink) (x : Pt ℤ) : jointDker K.b X (l := 0) ![] 0 e x =
    (if x = jT K.b e then 1 else 0) - (if x = jS K.b e then 1 else 0) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  rw [jointDker_eq K X]
  rcases e with e | e
  · exact Dker0_zero _ e x
  · show (Dker0 X).mul (M3.Joint.restrZ K.b) 0 e x = _
    have hne : e.tgt ≠ e.1 := fun q => Lib.Misc.unit_ne_zero e.2 (add_eq_left.1 q)
    rw [mul_zero_apply, tsum_eq_sum (s := {e.tgt, e.1}) fun y hy => ?_, Finset.sum_pair hne]
    · rw [Dker0_zero, Dker0_zero, if_pos rfl, if_neg hne, if_neg hne.symm, if_pos rfl]
      simp only [M3.Joint.restrZ, true_and, sub_zero, zero_sub, one_mul, neg_mul]
      exact (sub_eq_add_neg _ _).symm
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [Dker0_zero, if_neg hy.1, if_neg hy.2, sub_zero, zero_mul]

theorem dK_zero (e : JLink) (x : Pt ℤ) (α β : LieIdx N) : vD K.b X 0 ![(.inl e, α), (.inr x, β)] 0 =
    (if x = jT K.b e ∧ α = β then 1 else 0) - (if x = jS K.b e ∧ α = β then 1 else 0) := by
  rw [dK_emb, emb_at Sum.inl_injective Sum.inr_injective]
  show jointDker K.b X (l := 0) ![] 0 e x α β = _
  rw [jointD_zero, Matrix.sub_apply]
  congr 1
  · by_cases h : x = jT K.b e
    · simp [h, Matrix.one_apply]
    · simp [h]
  · by_cases h : x = jS K.b e
    · simp [h, Matrix.one_apply]
    · simp [h]

theorem dK_off {p q : JSlot N} (h : (∃ x, p.1 = .inr x) ∨ ∃ e, q.1 = .inl e) : vD K.b X 0 ![p, q] = 0 := by
  rw [dK_emb]
  rcases h with ⟨x, h⟩ | ⟨e, h⟩
  · exact emb_off_l _ (by rw [h]; rintro ⟨s, hs⟩; exact Sum.inl_ne_inr hs) _
  · exact emb_off_r _ _ (by rw [h]; rintro ⟨s, hs⟩; exact Sum.inr_ne_inl hs)

/-- **`Σ_x (e - x)_i 𝒟⁰(e,x)` is minus the component `i` of the link.** -/
theorem dK_sum (e : JLink) (α : LieIdx N) (i : Dir) (c : LieIdx N → ℝ) :
    ∑' x : JSlot N, ((jointSiteSites K.b).pos (.inl e) i - (jointSiteSites K.b).pos x.1 i) * vD K.b X 0 ![(.inl e, α), x] 0 *
      Sum.elim (fun _ => 0) (fun _ => c x.2) x.1 = -(jlen K.b e * (if jdir e = i then 1 else 0) * c α) := by
  classical
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hne := jT_ne hb e
  have hne' : ((.inr (jT K.b e), α) : JSlot N) ≠ (.inr (jS K.b e), α) := fun q => hne (Sum.inr_injective (Prod.mk.inj q).1)
  rw [tsum_eq_sum (s := ({((.inr (jT K.b e), α) : JSlot N), (.inr (jS K.b e), α)} : Finset (JSlot N))) fun x hx => ?_, Finset.sum_pair hne']
  · rw [dK_zero, dK_zero, if_pos ⟨rfl, rfl⟩, if_neg fun q => hne q.1, if_neg fun q => hne q.1.symm, if_pos ⟨rfl, rfl⟩, ← jT_sub hb]
    show (_ - (finePtSites K.b).pos (jT K.b e) i) * _ * c α + (_ - (finePtSites K.b).pos (jS K.b e) i) * _ * c α = _
    ring
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨x | x, β⟩ := x
    · exact mul_zero _
    · rw [dK_zero, if_neg fun q => hx.1 (by rw [q.1, q.2]), if_neg fun q => hx.2 (by rw [q.1, q.2]), sub_zero, mul_zero, zero_mul]

/-- **At `t = 0` `𝓘₀` is the identity of the colours.** -/
theorem i0_sum (x : JSlot N) (c : LieIdx N → ℝ) : ∑' y : JSlot N, i0K K X ![x, y] 0 * Sum.elim (fun _ => 0) (fun _ => c y.2) y.1 =
    Sum.elim (fun _ => 0) (fun _ => c x.2) x.1 := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  obtain ⟨x | x, α⟩ := x
  · refine (tsum_congr fun y => ?_).trans tsum_zero
    rw [show i0K K X ![(.inl x, α), y] = 0 from
      emb_off_l (j := Sum.inr) (j' := jcp K.b) (IzeroKer K X) (by rintro ⟨s, hs⟩; exact Sum.inr_ne_inl hs) y]
    exact zero_mul _
  · have hv : ∀ (y : Pt ℤ) (β : LieIdx N), i0K K X ![(.inr x, α), (jcp K.b y, β)] 0 =
        if cellBaseZ K.b x = coarseZ K.b y then (if α = β then 1 else 0) else 0 := fun y β => by
      rw [show i0K K X ![(.inr x, α), (jcp K.b y, β)] = tl (IzeroKer K X).lab (x, α) (y, β) from
        emb_at (j := Sum.inr) (j' := jcp K.b) Sum.inr_injective (jcp_inj hb) (IzeroKer K X) x α y β]
      show (if cellBaseZ K.b x = coarseZ K.b y then taylorCoeff (0 : ℕ) fun t => Upsilon X t ((finePtSites K.b).pos x) (ptR y) α β else 0) = _
      by_cases h : cellBaseZ K.b x = coarseZ K.b y
      · rw [if_pos h, if_pos h, YMFlow.Lib.Taylor.taylorCoeff_zero_eq, YMFlow.Lib.Misc.Upsilon_zero, Matrix.one_apply]
      · rw [if_neg h, if_neg h]
    have hx : cellBaseZ K.b x = coarseZ K.b (fun k => x k / K.b) := rfl
    rw [tsum_eq_single (jcp K.b (fun k => x k / K.b), α) fun y hy => ?_]
    · rw [hv, if_pos hx, if_pos rfl, one_mul]; rfl
    · by_cases q : ∃ s, jcp K.b s = y.1
      · obtain ⟨s, hs⟩ := q
        obtain ⟨y, β⟩ := y
        obtain rfl : jcp K.b s = y := hs
        rw [hv]
        by_cases h : cellBaseZ K.b x = coarseZ K.b s
        · rw [if_pos h, if_neg fun h2 => hy ?_, zero_mul]
          rw [← h2, ← Lib.LatticeSym.coarseZ_inj hb (hx.symm.trans h)]
        · rw [if_neg h, zero_mul]
      · rw [show i0K K X ![(.inr x, α), y] = 0 from emb_off_r (j := Sum.inr) (j' := jcp K.b) (IzeroKer K X) _ q]
        exact zero_mul _

end Zero

end YMFlow.M3.Proofs.Compare
