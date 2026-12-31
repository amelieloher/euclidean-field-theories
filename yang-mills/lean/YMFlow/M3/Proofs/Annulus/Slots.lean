module

public import YMFlow.M3.Proofs.Annulus.Mix
public import YMFlow.M3.Proofs.Annulus.Contract

/-!
# l.annulus, helper: the mixed derivative of three shifted lines at one `t` (B:988-992)

With the offsets `s e` at the slot `b₁` and `s' e'` at the slot `b₂` (zero elsewhere), `∂_s∂_{s'}` of the product
of the three shifted lines `e^{u_c·D⁽¹⁾}e^{u'_c·D⁽²⁾}F_c(x)` is the product of the lines with `e·D⁽¹⁾` applied at
`b₁` and `e'·D⁽²⁾` at `b₂` (x.lineframe (iii)).
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

/-! ## Mixed derivatives of products -/

lemma mix_prod_ne {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ → ℝ → ℝ) {b₁ b₂ : ι} (hne : b₁ ≠ b₂)
    (hA : ∀ c, c ≠ b₁ → ∀ s s', φ c s s' = φ c 0 s') (hB : ∀ c, c ≠ b₂ → ∀ s s', φ c s s' = φ c s 0) :
    mix (fun s s' => ∏ c, φ c s s') =
      deriv (fun s => φ b₁ s 0) 0 * deriv (fun s' => φ b₂ 0 s') 0 * ∏ c ∈ (univ.erase b₁).erase b₂, φ c 0 0 := by
  have hm2 : b₂ ∈ univ.erase b₁ := mem_erase.2 ⟨hne.symm, mem_univ _⟩
  have e : ∀ s s', ∏ c, φ c s s' = φ b₁ s 0 * φ b₂ 0 s' * ∏ c ∈ (univ.erase b₁).erase b₂, φ c 0 0 := by
    intro s s'
    rw [← mul_prod_erase univ (fun c => φ c s s') (mem_univ b₁),
      ← mul_prod_erase (univ.erase b₁) (fun c => φ c s s') hm2, hB b₁ hne s s', hA b₂ hne.symm s s', mul_assoc]
    congr 2
    refine prod_congr rfl fun c hc => ?_
    have h1 : c ≠ b₂ := (mem_erase.1 hc).1
    have h2 : c ≠ b₁ := (mem_erase.1 (mem_erase.1 hc).2).1
    rw [hA c h2, hB c h1]
  rw [show (fun s s' => ∏ c, φ c s s') = fun s s' =>
    φ b₁ s 0 * φ b₂ 0 s' * ∏ c ∈ (univ.erase b₁).erase b₂, φ c 0 0 from funext₂ e]
  exact mix_sep _ _ _

lemma mix_prod_eq {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ → ℝ → ℝ) (b : ι)
    (hA : ∀ c, c ≠ b → ∀ s s', φ c s s' = φ c 0 0) :
    mix (fun s s' => ∏ c, φ c s s') = mix (φ b) * ∏ c ∈ univ.erase b, φ c 0 0 := by
  have e : ∀ s s', ∏ c, φ c s s' = φ b s s' * ∏ c ∈ univ.erase b, φ c 0 0 := by
    intro s s'
    rw [← mul_prod_erase univ (fun c => φ c s s') (mem_univ b)]
    congr 1
    exact prod_congr rfl fun c hc => hA c (mem_erase.1 hc).1 s s'
  rw [show (fun s s' => ∏ c, φ c s s') = fun s s' => φ b s s' * ∏ c ∈ univ.erase b, φ c 0 0 from funext₂ e]
  exact mix_mul_const _ _

/-! ## Shifts -/

variable {N : ℕ}

lemma shift1_zero (X : Lie N) (t : ℝ) (F : (Dir → ℝ) → LieEnd N) : LineFrame.shift1 X t 0 F = F := by
  funext x; simp [LineFrame.shift1, LineFrame.dot4]

lemma shift2_zero (X : Lie N) (t : ℝ) (F : (Dir → ℝ) → LieEnd N) : LineFrame.shift2 X t 0 F = F := by
  funext x; simp [LineFrame.shift2, LineFrame.dot4]

/-- The value of the slot `c`: `e·D⁽¹⁾` applied if `c = b₁`, `e'·D⁽²⁾` if `c = b₂`. -/
def slotV (X : Lie N) (t : ℝ) (F : Fin 3 → (Dir → ℝ) → LieEnd N) (b₁ b₂ : Fin 3) (e e' x : Dir → ℝ) (c : Fin 3) :
    LieEnd N :=
  if c = b₁ then
    (if c = b₂ then LineFrame.uD1 X t e (LineFrame.uD2 X t e' (F c)) x else LineFrame.uD1 X t e (F c) x)
  else (if c = b₂ then LineFrame.uD2 X t e' (F c) x else F c x)

/-- The shifted line of the slot `c`. -/
def shL (X : Lie N) (t : ℝ) (F : Fin 3 → (Dir → ℝ) → LieEnd N) (b₁ b₂ : Fin 3) (e e' x : Dir → ℝ)
    (q r : Fin 3 → LieIdx N) (c : Fin 3) (s s' : ℝ) : ℝ :=
  LineFrame.shift1 X t (s • (Pi.single b₁ e : Fin 3 → Dir → ℝ) c)
    (LineFrame.shift2 X t (s' • (Pi.single b₂ e' : Fin 3 → Dir → ℝ) c) (F c)) x (q c) (r c)

section

variable (X : Lie N) (t : ℝ) (F : Fin 3 → (Dir → ℝ) → LieEnd N) (b₁ b₂ : Fin 3) (e e' x : Dir → ℝ)
  (q r : Fin 3 → LieIdx N)

lemma shL_A {c : Fin 3} (hc : c ≠ b₁) (s s' : ℝ) :
    shL X t F b₁ b₂ e e' x q r c s s' = shL X t F b₁ b₂ e e' x q r c 0 s' := by
  simp [shL, Pi.single_eq_of_ne hc]

lemma shL_B {c : Fin 3} (hc : c ≠ b₂) (s s' : ℝ) :
    shL X t F b₁ b₂ e e' x q r c s s' = shL X t F b₁ b₂ e e' x q r c s 0 := by
  simp [shL, Pi.single_eq_of_ne hc]

lemma shL_00 (c : Fin 3) : shL X t F b₁ b₂ e e' x q r c 0 0 = F c x (q c) (r c) := by
  simp [shL, shift1_zero, shift2_zero]

end

variable (hLF : M3.LineFrame.Stmt N) (X : Lie N) (t : ℝ) (F : Fin 3 → (Dir → ℝ) → LieEnd N)
  (hF : ∀ c α β, ContDiff ℝ ∞ fun z => F c z α β) (e e' x : Dir → ℝ) (q r : Fin 3 → LieIdx N)
include hLF hF

lemma deriv_shL1 (b₁ b₂ : Fin 3) :
    deriv (fun s => shL X t F b₁ b₂ e e' x q r b₁ s 0) 0 = LineFrame.uD1 X t e (F b₁) x (q b₁) (r b₁) := by
  have h := hLF.2.2 X t (F b₁) (hF b₁) e 0 x 1 0 (q b₁) (r b₁)
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Function.iterate_one, Function.iterate_zero, id,
    smul_zero, shift2_zero] at h
  simpa [shL, shift2_zero] using h

lemma deriv_shL2 (b₁ b₂ : Fin 3) :
    deriv (fun s' => shL X t F b₁ b₂ e e' x q r b₂ 0 s') 0 = LineFrame.uD2 X t e' (F b₂) x (q b₂) (r b₂) := by
  have h := hLF.2.2 X t (F b₂) (hF b₂) 0 e' x 0 1 (q b₂) (r b₂)
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Function.iterate_one, Function.iterate_zero, id,
    smul_zero, shift1_zero] at h
  simpa [shL, shift1_zero] using h

lemma mix_shL (b : Fin 3) :
    mix (shL X t F b b e e' x q r b) =
      LineFrame.uD1 X t e (LineFrame.uD2 X t e' (F b)) x (q b) (r b) := by
  have h := hLF.2.2 X t (F b) (hF b) e e' x 1 1 (q b) (r b)
  simp only [iteratedDeriv_one, Function.iterate_one] at h
  simpa [shL, mix] using h

/-- **The mixed derivative of three shifted lines at one `t`.** -/
theorem mix_slots (b₁ b₂ : Fin 3) :
    mix (fun s s' => ∏ c, shL X t F b₁ b₂ e e' x q r c s s') =
      ∏ c, slotV X t F b₁ b₂ e e' x c (q c) (r c) := by
  by_cases h : b₁ = b₂
  · subst h
    rw [mix_prod_eq _ b₁ fun c hc s s' => by rw [shL_A X t F b₁ b₁ e e' x q r hc, shL_B X t F b₁ b₁ e e' x q r hc],
      mix_shL hLF X t F hF e e' x q r, ← mul_prod_erase univ _ (mem_univ b₁)]
    simp only [slotV, if_true]
    congr 1
    refine prod_congr rfl fun c hc => ?_
    simp only [if_neg (mem_erase.1 hc).1, shL_00]
  · rw [mix_prod_ne _ h (fun c hc s s' => shL_A X t F b₁ b₂ e e' x q r hc s s')
      (fun c hc s s' => shL_B X t F b₁ b₂ e e' x q r hc s s'), deriv_shL1 hLF X t F hF e e' x q r,
      deriv_shL2 hLF X t F hF e e' x q r, ← mul_prod_erase univ _ (mem_univ b₁),
      ← mul_prod_erase (univ.erase b₁) _ (mem_erase.2 ⟨Ne.symm h, mem_univ b₂⟩), mul_assoc]
    simp only [slotV, if_true, if_neg h, if_neg (Ne.symm h)]
    congr 2
    refine prod_congr rfl fun c hc => ?_
    rw [if_neg (mem_erase.1 (mem_erase.1 hc).2).1, if_neg (mem_erase.1 hc).1, shL_00]

end YMFlow.M3.Proofs.Annulus
