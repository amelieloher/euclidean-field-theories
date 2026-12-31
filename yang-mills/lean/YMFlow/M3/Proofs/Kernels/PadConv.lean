module

public import YMFlow.M3.Proofs.Kernels.PadSym

/-!
# l.kernels, helper: the lattice products with the extension of `ĝ`

For functions `Gf_b ≡ (2π)⁻⁴ext(ĝ_b)` modulo polynomials on the cosets: the convolution with `p` is `δ` plus a
polynomial (`PG_poly`), and the two products with a kernel `v` whose symbol intertwines `q` with itself differ by a
polynomial (`GV_poly`).
-/

@[expose] public section

noncomputable section

open Set Complex

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {N : ℕ} {χ : ℝ → ℝ}

/-- `(2π)⁻⁴`. -/
def cpi : ℂ := (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹

lemma cpi_mul : cpi * (2 * (Real.pi : ℂ)) ^ 4 = 1 := by
  unfold cpi
  have : ((2 * (Real.pi : ℂ)) ^ 4) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact pow_ne_zero 4 (mul_ne_zero two_ne_zero this)
  push_cast
  exact inv_mul_cancel₀ this

/-- The inverse symbols of the kernel `p`. -/
abbrev ghat (X : Lie N) (p : ℕ → Us → Us → LieEnd N) : ℕ → (Dir → ℝ) → Matrix (Ui N) (Ui N) ℂ :=
  gF (AmU X) (symF p)

/-- `Gf ≡ (2π)⁻⁴ext(ĝ)` modulo polynomials. -/
def IsExt (χ : ℝ → ℝ) (X : Lie N) (p : ℕ → Us → Us → LieEnd N)
    (Gf : ℕ → Option Dir → Option Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ) : Prop :=
  ∀ b ≤ 2, ∀ o o' δ β, EqP (cosU o o') (Gf b o o' δ β) fun d => cpi * ext χ 3 (entF (ghat X p) b o o' δ β) d

/-- The data of the symbols of `p`. -/
abbrev SD (p : ℕ → Us → Us → LieEnd N) : Prop := SymData (symF p 0) (symF p 1) (symF p 2)

lemma good_ghat (X : Lie N) {p : ℕ → Us → Us → LieEnd N} (hd : SD p) {b : ℕ} (hb : b ≤ 2) (o o' : Option Dir)
    (δ β : LieIdx N) : Good (-6) (entF (ghat X p) b o o' δ β) (cosU o o') := by
  have h : IsSy ((-6 : ℤ) : ℝ) (ghat X p b) := by
    refine (isSy_gF hd hb).mono ?_
    have : (b : ℝ) ≤ 2 := by exact_mod_cast hb
    push_cast; linarith
  exact good_of_qper h (fun c => qper_gF X p c b) (o, δ) (o', β)

lemma uU_self (o : Option Dir) (z : Pt ℤ) : uU o o z = fun a => (z a : ℝ) := by
  funext a
  show ptR z a + offU o a - offU o a = _
  simp [ptR]

/-- The extension of a constant matrix entry `[p = p']`. -/
lemma ext_one3 (hχ : IsCutoff χ) (n m : ℕ) (o o' : Option Dir) (α β : LieIdx N) :
    ∃ h, IsPoly h ∧ ∀ d ∈ cosU o o', cpi * ext χ n (fun k => (one3 m k : Matrix (Ui N) (Ui N) ℂ) (o, α) (o', β)) d =
      (if m = 0 ∧ o = o' ∧ α = β ∧ d = 0 then 1 else 0) + h d := by
  by_cases h : m = 0 ∧ o = o' ∧ α = β
  · obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨h, hp, hh⟩ := ext_const hχ n 1
    refine ⟨fun d => cpi * h d, ⟨n, hp.const_mul _⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    have e : (fun k => (one3 0 k : Matrix (Ui N) (Ui N) ℂ) (o, α) (o, α)) = fun _ => 1 := by
      funext k; simp [one3]
    have e0 : uU o o z = 0 ↔ z = 0 := by
      rw [uU_self]
      constructor
      · intro h; funext a
        have := congrFun h a
        simpa using this
      · rintro rfl; funext a; simp
    rw [e]
    simp only [true_and]
    show cpi * ext χ n (fun _ => 1) (uU o o z) = (if uU o o z = 0 then 1 else 0) + cpi * h (uU o o z)
    have h2 := hh z
    rw [← uU_self o z] at h2
    rw [h2, mul_add]
    simp only [e0]
    split_ifs
    · rw [one_mul, cpi_mul]
    · simp
  · refine ⟨fun _ => 0, isPoly_zero, fun d _ => ?_⟩
    have e : (fun k => (one3 m k : Matrix (Ui N) (Ui N) ℂ) (o, α) (o', β)) = fun _ => 0 := by
      funext k
      unfold one3
      split_ifs with hm
      · rw [Matrix.one_apply_ne]
        intro hne
        rw [Prod.mk.injEq] at hne
        exact h ⟨hm, hne.1, hne.2⟩
      · rfl
    rw [e, if_neg (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩)]
    simp [ext]


/-- **`p ⊛ g = δ` modulo polynomials.** -/
theorem PG_poly (hχ : IsCutoff χ) (X : Lie N) {p : ℕ → Us → Us → LieEnd N} (hm : ∀ n, MomK padL padL (p n))
    (hd : SD p) {Gf : ℕ → Option Dir → Option Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ} (hG : IsExt χ X p Gf)
    {m : ℕ} (hm2 : m ≤ 2) (o o'' : Option Dir) (α β : LieIdx N) :
    (∀ d ∈ cosU o o'', ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ τ', Summable fun y => cKer padL padL (p a) o τ' γ δ y *
      ((wE e (uU o τ' y) (d - uU o τ' y) : ℂ) * Gf (m - e - a) τ' o'' δ β (d - uU o τ' y))) ∧
    ∃ h, IsPoly h ∧ ∀ d ∈ cosU o o'', HH X padL padL p Gf m o o'' α β d =
      (if m = 0 ∧ o = o'' ∧ α = β ∧ d = 0 then 1 else 0) + h d := by
  obtain ⟨h1, h2⟩ := HH_eqP (Ls := padL) (Ls' := padL) (Ls'' := padL) hχ X (fun a _ => hm a)
    (fun b hb τ' τ'' δ β => good_ghat X hd hb τ' τ'' δ β) hG (by norm_num) hm2 o o'' α β
  refine ⟨h1, ?_⟩
  obtain ⟨g, hg, hgd⟩ := h2
  obtain ⟨h, hh, hhd⟩ := ext_one3 (N := N) hχ (3 + 2) m o o'' α β
  refine ⟨fun d => h d + g d, hh.add hg, fun d hd' => ?_⟩
  rw [hgd d hd', ← add_assoc, ← hhd d hd']
  congr 1
  refine congrArg (fun z => cpi * z) (ext_congr χ (3 + 2) (fun k hk => ?_) d)
  rw [SS_eq_stp X hm (sm_gF hd) hm2 o o'' α β hk, stp_gF hd m hk]

/-- The function of the mirror convolution `g ⊛ v`. -/
def HHR (X : Lie N) (v : ℕ → Us → Us → LieEnd N)
    (Gf : ℕ → Option Dir → Option Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ) (m : ℕ) (o o'' : Option Dir)
    (α β : LieIdx N) (d : Dir → ℝ) : ℂ :=
  ∑ e ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - e + 1), ∑ γ, ∑ δ,
    ∑ τ', (((adMat X ^ e) α γ : ℝ) : ℂ) * ∑' y, cKerR padL padL (v (m - e - a)) τ' o'' δ β y *
      ((((-1) ^ e * wE e (uU τ' o'' y) (d - uU τ' o'' y) : ℝ) : ℂ) * Gf a o τ' γ δ (d - uU τ' o'' y))

/-- **`g ⊛ v = v ⊛ g` modulo polynomials** for `q ⋆ v̂ = v̂ ⋆ q`. -/
theorem GV_poly (hχ : IsCutoff χ) (X : Lie N) {p v : ℕ → Us → Us → LieEnd N} (hm : ∀ n, MomK padL padL (p n))
    (hd : SD p) (hvt : ∀ n, TIK padL padL (v n)) (hvm : ∀ n, MomK padL padL (v n))
    (hA : ∀ n, ComO (AmU X) (symF p n)) (hAv : ∀ n, ComO (AmU X) (symF v n))
    (hpv : ∀ n, EqOn (stp (AmU X) (symF p) (symF v) n) (stp (AmU X) (symF v) (symF p) n) Om)
    {Gf : ℕ → Option Dir → Option Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℂ} (hG : IsExt χ X p Gf)
    {m : ℕ} (hm2 : m ≤ 2) (o o'' : Option Dir) (α β : LieIdx N) :
    (∀ d ∈ cosU o o'', ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ τ', Summable fun y =>
      cKerR padL padL (v (m - e - a)) τ' o'' δ β y * ((((-1) ^ e * wE e (uU τ' o'' y)
        (d - uU τ' o'' y) : ℝ) : ℂ) * Gf a o τ' γ δ (d - uU τ' o'' y))) ∧
    (∀ d ∈ cosU o o'', ∀ e ≤ m, ∀ a ≤ m - e, ∀ γ δ τ', Summable fun y => cKer padL padL (v a) o τ' γ δ y *
      ((wE e (uU o τ' y) (d - uU o τ' y) : ℂ) * Gf (m - e - a) τ' o'' δ β (d - uU o τ' y))) ∧
    ∃ h, IsPoly h ∧ ∀ d ∈ cosU o o'',
      HHR X v Gf m o o'' α β d - HH X padL padL v Gf m o o'' α β d = h d := by
  obtain ⟨a1, a2⟩ := HHR_eqP (Ls := padL) (Ls' := padL) (Ls'' := padL) hχ X
    (fun b _ => momKR_of_momK (hvt b) (hvm b)) (fun b hb τ τ' γ δ => good_ghat X hd hb τ τ' γ δ) hG (by norm_num) hm2
    o o'' α β
  obtain ⟨b1, b2⟩ := HH_eqP (Ls := padL) (Ls' := padL) (Ls'' := padL) hχ X (fun a _ => hvm a)
    (fun b hb τ' τ'' δ β => good_ghat X hd hb τ' τ'' δ β) hG (by norm_num) hm2 o o'' α β
  refine ⟨a1, b1, ?_⟩
  obtain ⟨g, hg, hgd⟩ := a2
  obtain ⟨h, hh, hhd⟩ := b2
  refine ⟨fun d => g d - h d, hg.sub hh, fun d hd' => ?_⟩
  rw [show HHR X v Gf m o o'' α β d = _ from hgd d hd', hhd d hd']
  have e : ext χ (3 + 2) (SSR X padL padL v (entF (ghat X p)) m o o'' α β) d =
      ext χ (3 + 2) (SS X padL padL v (entF (ghat X p)) m o o'' α β) d := by
    refine ext_congr χ (3 + 2) (fun k hk => ?_) d
    rw [SS_eq_stp X hvm (sm_gF hd) hm2 o o'' α β hk, SSR_eq_stp X hvt hvm (sm_gF hd) hm2 o o'' α β hk,
      stp_intertwine (sm_symF hm) (sm_gF hd) (sm_symF hvm) hA hAv hd.2.2.2.1 (stp_gF hd) hpv m hm2 hk]
  beta_reduce
  rw [e]
  ring

end YMFlow.M3.Proofs.Kernels
