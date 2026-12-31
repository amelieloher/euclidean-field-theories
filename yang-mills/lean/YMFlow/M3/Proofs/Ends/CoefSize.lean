module

public import YMFlow.M3.Proofs.Ends.LeadFn
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.PK2

/-!
# l.ends, helper: the sizes of kernels given by their frame coefficients (B:506-508, B:632)

`CS b Λ Sz`: the functions `Λ R j s s' α β` of two joint sites have the size `Sz`. This is `TKer.HasSize` of a kernel with these coefficients in transport
frames (`hasSize_of_cs`). `lead_cs`: the line `|s||s'| G̊_R` has the size `R⁻²`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open scoped ContDiff

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {b : ℕ}

/-- The displacement of two joint sites. -/
@[expose] def jd (b : ℕ) (s s' : JSite) : Dir → ℝ := (jointSiteSites b).pos s - (jointSiteSites b).pos s'

/-- Functions of two joint sites of the size `Sz`. -/
@[expose] def CS (b : ℕ) (Λ : ℝ → Fin 3 → JSite → JSite → LieIdx N → LieIdx N → ℝ) (Sz : ℝ → ℝ) : Prop :=
  (∃ Fn : STyp → STyp → LieIdx N → LieIdx N → ℝ → Fin 3 → (Dir → ℝ) → ℝ,
    (∀ R : ℝ, 2 ≤ R → ∀ j s s' α β, R / 4 ≤ enorm4 (jd b s s') → enorm4 (jd b s s') ≤ 4 * R →
      Λ R j s s' α β = Fn (sType b s) (sType b s') α β R j (jd b s s')) ∧ ∀ τ τ' α β, HasSizeFun (Fn τ τ' α β) Sz) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ j s s' α β, |Λ R j s s' α β| ≤ C * Sz R * (R + enorm4 (jd b s s')) ^ C

theorem hasSize_of_cs {X : Lie N} {F : ℝ → TKer N JSite JSite} {Λ : ℝ → Fin 3 → JSite → JSite → LieIdx N → LieIdx N → ℝ} {Sz : ℝ → ℝ}
    (hF : ∀ R, 2 ≤ R → ∀ (j : Fin 3) s s' α β,
      taylorCoeff j (fun t => (F R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) = Λ R j s s' α β) (h : CS b Λ Sz)
    (h0 : ∀ R, 2 ≤ R → 0 ≤ Sz R) : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) F Sz := by
  obtain ⟨⟨Fn, h1, h2⟩, C, _, h3⟩ := h
  refine ⟨h0, ⟨Fn, fun R hR j s s' α β a b => (hF R hR j s s' α β).trans (h1 R hR j s s' α β a b), h2⟩, C, fun R hR j s s' α β => ?_⟩
  rw [hF R hR]; exact h3 R hR j s s' α β

theorem hasSizeFun_mono {F : ℝ → Fin 3 → (Dir → ℝ) → ℝ} {S S' : ℝ → ℝ} (h : HasSizeFun F S) (hS : ∀ R, 2 ≤ R → S R ≤ S' R) : HasSizeFun F S' := by
  obtain ⟨h0, C, Cq, h1⟩ := h
  refine ⟨fun R hR => (h0 R hR).trans (hS R hR), C, fun q => max (Cq q) 0, fun R hR j x a b => ⟨(h1 R hR j x a b).1, fun q => ((h1 R hR j x a b).2 q).trans ?_⟩⟩
  have hR0 : 0 < R := by linarith
  have l0 := zero_le_one.trans (Lib.Taylor.one_le_one_add_log hR)
  have r0 := Real.rpow_nonneg hR0.le (-(q : ℝ))
  have r1 := Real.rpow_nonneg l0 C
  have := h0 R hR
  have := hS R hR
  gcongr
  exact le_max_left _ _

theorem hasSizeFun_add {F G : ℝ → Fin 3 → (Dir → ℝ) → ℝ} {S : ℝ → ℝ} (h : HasSizeFun F S) (h' : HasSizeFun G S) : HasSizeFun (fun R j x => F R j x + G R j x) S := by
  obtain ⟨h0, C, Cq, h1⟩ := h
  obtain ⟨_, C', Cq', h2⟩ := h'
  refine ⟨h0, max C C', fun q => max (Cq q) 0 + max (Cq' q) 0, fun R hR j x a b => ?_⟩
  obtain ⟨c1, d1⟩ := h1 R hR j x a b
  obtain ⟨c2, d2⟩ := h2 R hR j x a b
  refine ⟨c1.add c2, fun q => ?_⟩
  have hR0 : 0 < R := by linarith
  have hl := Lib.Taylor.one_le_one_add_log hR
  have l0 := zero_le_one.trans hl
  have s0 := h0 R hR
  have r0 := Real.rpow_nonneg hR0.le (-(q : ℝ))
  have e : iteratedFDeriv ℝ q (fun x => F R j x + G R j x) x = iteratedFDeriv ℝ q (F R j) x + iteratedFDeriv ℝ q (G R j) x :=
    iteratedFDeriv_add_apply (c1.of_le (by exact_mod_cast le_top)) (c2.of_le (by exact_mod_cast le_top))
  rw [e]
  have k1 : ‖iteratedFDeriv ℝ q (F R j) x‖ ≤ max (Cq q) 0 * S R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ max C C' := by
    refine (d1 q).trans ?_
    have := Real.rpow_nonneg l0 C
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  have k2 : ‖iteratedFDeriv ℝ q (G R j) x‖ ≤ max (Cq' q) 0 * S R * R ^ (-(q : ℝ)) * R ^ (2 * (j : ℕ)) * (1 + Real.log R) ^ max C C' := by
    refine (d2 q).trans ?_
    have := Real.rpow_nonneg l0 C'
    gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
  ring

theorem hasSizeFun_const {F : ℝ → Fin 3 → (Dir → ℝ) → ℝ} {S : ℝ → ℝ} (h : HasSizeFun F S) (a : ℝ) : HasSizeFun (fun R j x => a * F R j x) S := by
  obtain ⟨h0, C, Cq, h1⟩ := h
  refine ⟨h0, C, fun q => |a| * Cq q, fun R hR j x u v => ?_⟩
  obtain ⟨c1, d1⟩ := h1 R hR j x u v
  refine ⟨contDiffAt_const.mul c1, fun q => ?_⟩
  have e : iteratedFDeriv ℝ q (fun x => a * F R j x) x = a • iteratedFDeriv ℝ q (F R j) x :=
    iteratedFDeriv_const_smul_apply (a := a) (c1.of_le (by exact_mod_cast le_top))
  rw [e, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (d1 q) (abs_nonneg a)).trans (le_of_eq ?_)
  ring

theorem hasSizeFun_zero {S : ℝ → ℝ} (h0 : ∀ R, 2 ≤ R → 0 ≤ S R) : HasSizeFun (fun _ _ _ => 0) S := by
  refine ⟨h0, 0, fun _ => 0, fun R hR j x u v => ⟨contDiffAt_const, fun q => ?_⟩⟩
  show ‖iteratedFDeriv ℝ q (fun _ : Dir → ℝ => (0 : ℝ)) x‖ ≤ 0 * S R * _ * _ * _
  rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  simp only [zero_mul, le_refl]

namespace CS

variable {Λ Λ' : ℝ → Fin 3 → JSite → JSite → LieIdx N → LieIdx N → ℝ} {Sz Sz' : ℝ → ℝ}

theorem mono (h : CS b Λ Sz) (hS : ∀ R, 2 ≤ R → Sz R ≤ Sz' R) : CS b Λ Sz' := by
  obtain ⟨⟨Fn, h1, h2⟩, C, hC, h3⟩ := h
  refine ⟨⟨Fn, h1, fun τ τ' α β => hasSizeFun_mono (h2 τ τ' α β) hS⟩, C, hC, fun R hR j s s' α β => (h3 R hR j s s' α β).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS R hR) hC) (Real.rpow_nonneg (by have := enorm4_nonneg (jd b s s'); linarith) _)

theorem add (h : CS b Λ Sz) (h' : CS b Λ' Sz) (h0 : ∀ R, 2 ≤ R → 0 ≤ Sz R) : CS b (fun R j s s' α β => Λ R j s s' α β + Λ' R j s s' α β) Sz := by
  obtain ⟨⟨Fn, h1, h2⟩, C, hC, h3⟩ := h
  obtain ⟨⟨Fn', h1', h2'⟩, C', hC', h3'⟩ := h'
  refine ⟨⟨fun τ τ' α β R j x => Fn τ τ' α β R j x + Fn' τ τ' α β R j x,
    fun R hR j s s' α β u v => congrArg₂ (· + ·) (h1 R hR j s s' α β u v) (h1' R hR j s s' α β u v),
    fun τ τ' α β => hasSizeFun_add (h2 τ τ' α β) (h2' τ τ' α β)⟩, C + C', by linarith, fun R hR j s s' α β => ?_⟩
  have d0 := enorm4_nonneg (jd b s s')
  have m1 : 1 ≤ R + enorm4 (jd b s s') := by linarith
  have s0 := h0 R hR
  refine (abs_add_le _ _).trans ((add_le_add (h3 R hR j s s' α β) (h3' R hR j s s' α β)).trans ?_)
  have k1 := Real.rpow_le_rpow_of_exponent_le m1 (by linarith : C ≤ C + C')
  have k2 := Real.rpow_le_rpow_of_exponent_le m1 (by linarith : C' ≤ C + C')
  rw [add_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left k1 (by positivity)) (mul_le_mul_of_nonneg_left k2 (by positivity))

end CS

/-! ## The line of the continuum -/

/-- The length of a type of joint sites. -/
@[expose] def lenT (b : ℕ) : STyp → ℝ := Sum.elim (fun τ => if τ.1 then (b : ℝ)⁻¹ else 1) fun _ => 1

/-- The direction of a type. -/
@[expose] def dirT : STyp → Option Dir := Sum.elim (fun τ => some τ.2.2) fun _ => none

theorem lenT_eq (s : JSite) : lenT b (sType b s) = sLen b s := by
  rcases s with (e | e) | x <;> rfl

theorem dirT_eq (s : JSite) : dirT (sType b s) = sDir s := by
  rcases s with (e | e) | x <;> rfl

theorem lenT_le (hb : 0 < b) (τ : STyp) : |lenT b τ| ≤ 1 := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rcases τ with ⟨k, o, d⟩ | x
  · show |if k then (b : ℝ)⁻¹ else 1| ≤ 1
    split_ifs
    · rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hb'
    · rw [abs_one]
  · show |(1 : ℝ)| ≤ 1
    rw [abs_one]

/-- The functions of the directions, zero if one of the sites is a point. -/
@[expose] def f2 (X : Lie N) (o o' : Option Dir) (R : ℝ) (j : Fin 3) (α β : LieIdx N) (x : Dir → ℝ) : ℝ :=
  match o, o' with
  | some i, some i' => gcf X i i' α β R j x
  | _, _ => 0

theorem f2_size (X : Lie N) (o o' : Option Dir) (α β : LieIdx N) : HasSizeFun (fun R j => f2 X o o' R j α β) fun R => R⁻¹ ^ 2 := by
  have h0 : HasSizeFun (fun _ _ _ => 0) fun R : ℝ => R⁻¹ ^ 2 := hasSizeFun_zero fun R _ => by positivity
  rcases o with _ | i
  · exact h0
  · rcases o' with _ | i'
    · exact h0
    · exact gcf_size X i i' α β

/-- The coefficients of `|s||s'| G̊_R`. -/
@[expose] def led (b : ℕ) (X : Lie N) (R : ℝ) (j : Fin 3) (s s' : JSite) (α β : LieIdx N) : ℝ :=
  sLen b s * sLen b s' * f2 X (sDir s) (sDir s') R j α β (jd b s s')

/-- The displacements of two joint links are zero or at least `1/(2b)`. -/
theorem jd_sep (hb : 0 < b) (e e' : JLink) : jd b (.inl e) (.inl e') = 0 ∨ 1 / (2 * (b : ℝ)) ≤ enorm4 (jd b (.inl e) (.inl e')) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hz : ∀ e : JLink, ∃ z : Dir → ℤ, ∀ k, (jointSiteSites b).pos (.inl e) k = z k * (1 / (2 * (b : ℝ))) := fun e => by
    rcases e with e | e
    · refine ⟨fun k => 2 * e.1 k + if k = e.2 then 1 else 0, fun k => ?_⟩
      show (b : ℝ)⁻¹ * ((e.1 k : ℝ) + (1 / 2 : ℝ) * (Pi.single e.2 1 : Dir → ℝ) k) = ((2 * e.1 k + if k = e.2 then 1 else 0 : ℤ) : ℝ) * _
      rw [Pi.single_apply]
      by_cases q : k = e.2
      · rw [if_pos q, if_pos q]; push_cast; field_simp
      · rw [if_neg q, if_neg q]; push_cast; field_simp
    · refine ⟨fun k => (2 * e.1 k + if k = e.2 then 1 else 0) * b, fun k => ?_⟩
      show (e.1 k : ℝ) + (1 / 2 : ℝ) * (Pi.single e.2 1 : Dir → ℝ) k = (((2 * e.1 k + if k = e.2 then 1 else 0) * b : ℤ) : ℝ) * _
      rw [Pi.single_apply]
      by_cases q : k = e.2
      · rw [if_pos q, if_pos q]; push_cast; field_simp
      · rw [if_neg q, if_neg q]; push_cast; field_simp
  obtain ⟨z, hz1⟩ := hz e
  obtain ⟨z', hz2⟩ := hz e'
  by_cases q : z = z'
  · left
    funext k
    show (jointSiteSites b).pos (.inl e) k - (jointSiteSites b).pos (.inl e') k = 0
    rw [hz1, hz2, q, sub_self]
  · right
    obtain ⟨k, hk⟩ := Function.ne_iff.1 q
    refine le_trans ?_ (YMFlow.Lib.Misc.abs_le_enorm4 _ k)
    show _ ≤ |(jointSiteSites b).pos (.inl e) k - (jointSiteSites b).pos (.inl e') k|
    rw [hz1, hz2, ← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (b : ℝ)))]
    refine le_mul_of_one_le_left (by positivity) ?_
    have : (1 : ℤ) ≤ |z k - z' k| := Int.one_le_abs (sub_ne_zero.2 hk)
    exact_mod_cast this

theorem led_cs (hb : 0 < b) (X : Lie N) : CS b (led b X) fun R => R⁻¹ ^ 2 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨⟨fun τ τ' α β R j x => lenT b τ * lenT b τ' * f2 X (dirT τ) (dirT τ') R j α β x, fun R _ j s s' α β _ _ => ?_,
    fun τ τ' α β => hasSizeFun_const (f2_size X (dirT τ) (dirT τ') α β) _⟩, ?_⟩
  · show led b X R j s s' α β = lenT b (sType b s) * lenT b (sType b s') * f2 X (dirT (sType b s)) (dirT (sType b s')) R j α β (jd b s s')
    rw [lenT_eq, lenT_eq, dirT_eq, dirT_eq]
    rfl
  · obtain ⟨C, hC, h⟩ := gcf_glob X (δ := 1 / (2 * (b : ℝ))) (by positivity)
    refine ⟨max C 5, le_max_of_le_right (by norm_num), fun R hR j s s' α β => ?_⟩
    have hR0 : 0 < R := by linarith
    have d0 := enorm4_nonneg (jd b s s')
    have m1 : 1 ≤ R + enorm4 (jd b s s') := by linarith
    have hl : |sLen b s * sLen b s'| ≤ 1 := by
      rw [← lenT_eq, ← lenT_eq, abs_mul]
      exact mul_le_one₀ (lenT_le hb _) (abs_nonneg _) (lenT_le hb _)
    have hf : |f2 X (sDir s) (sDir s') R j α β (jd b s s')| ≤ C * (R + enorm4 (jd b s s')) ^ 3 := by
      have z : |(0 : ℝ)| ≤ C * (R + enorm4 (jd b s s')) ^ 3 := by rw [abs_zero]; positivity
      rcases s with e | x
      · rcases s' with e' | x'
        · exact h _ _ α β R j _ hR (jd_sep hb e e')
        · exact z
      · exact z
    unfold led
    rw [abs_mul]
    refine (mul_le_mul hl hf (abs_nonneg _) zero_le_one).trans ?_
    have k1 : (R + enorm4 (jd b s s')) ^ 5 ≤ (R + enorm4 (jd b s s')) ^ max C 5 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le m1 (by push_cast; exact le_max_right _ _)
    have k2 : 1 ≤ R⁻¹ ^ 2 * (R + enorm4 (jd b s s')) ^ 2 := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [inv_mul_eq_div, le_div_iff₀ hR0]; linarith
    calc 1 * (C * (R + enorm4 (jd b s s')) ^ 3) ≤ C * (R + enorm4 (jd b s s')) ^ 3 * (R⁻¹ ^ 2 * (R + enorm4 (jd b s s')) ^ 2) := by
          rw [one_mul]; exact le_mul_of_one_le_right (by positivity) k2
      _ = C * R⁻¹ ^ 2 * (R + enorm4 (jd b s s')) ^ 5 := by ring
      _ ≤ max C 5 * R⁻¹ ^ 2 * (R + enorm4 (jd b s s')) ^ max C 5 := by gcongr; exact le_max_left _ _

end YMFlow.M3.Proofs.Ends
