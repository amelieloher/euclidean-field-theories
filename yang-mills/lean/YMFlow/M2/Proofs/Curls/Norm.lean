module

public import YMFlow.M2.Proofs.Curls.MajD
public import YMFlow.M2.Proofs.Curls.Multi

/-!
# l.curls, several slots: the weighted norm and the bounded majorants

For a translation invariant `f`, `Nm ν i f = Σ_{cs : base(cs i) = 0} e^{ν diam cs} f cs` does not depend on
`i`. An operator in the slot `s` centred at the slot `t` is estimated with `i = t`: the weight of the
slot `s`, with the other slots fixed and the slot `t` at the origin, is admissible (`Adm`), and the
one-slot estimate applies. `Good u`: `u` is translation invariant with `Nm ν ‖u‖ₑ < ∞` for some `ν > 0`;
it gives the summability of the slices that the identities need.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-- `[0,∞]`-valued functions of `n` cubes. -/
abbrev En (n : ℕ) := (Fin n → Cell) → ℝ≥0∞

/-- The diameter of the base points (the paper's `diam`, in the maximum norm). -/
def dm {n : ℕ} (cs : Fin n → Cell) : ℕ :=
  Finset.univ.sup fun st : Fin n × Fin n => pdist (cs st.1).1 (cs st.2).1

/-- The weight `e^{ν diam}`. -/
def wt {n : ℕ} (ν : ℝ) (cs : Fin n → Cell) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ν * dm cs))

/-- The weighted norm with the slot `i` at the origin. -/
def Nm {n : ℕ} (ν : ℝ) (i : Fin n) (f : En n) : ℝ≥0∞ :=
  ∑' cs, if (cs i).1 = 0 then wt ν cs * f cs else 0

/-- Translation invariance of a `[0,∞]`-valued function. -/
def TIe {n : ℕ} (f : En n) : Prop := ∀ z cs, f (tau z cs) = f cs

/-- A bounded majorant: `Nm ν' (T f) ≤ C Nm ν f`. -/
def MB {n m : ℕ} (T : En n → En m) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ ν' : ℝ, 0 < ν' ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f, TIe f → ∀ i j, Nm ν' j (T f) ≤ C * Nm ν i f

/-- A good majorant: monotone, translation invariant, bounded. -/
def MOk {n m : ℕ} (T : En n → En m) : Prop := Monotone T ∧ (∀ f, TIe f → TIe (T f)) ∧ MB T

/-! ## Distances -/

theorem dm_le_iff {n : ℕ} {cs : Fin n → Cell} {k : ℕ} :
    dm cs ≤ k ↔ ∀ a b, pdist (cs a).1 (cs b).1 ≤ k := by
  simp [dm, Finset.sup_le_iff]

theorem le_dm {n : ℕ} (cs : Fin n → Cell) (a b : Fin n) : pdist (cs a).1 (cs b).1 ≤ dm cs :=
  dm_le_iff.1 le_rfl a b

theorem dm_tau {n : ℕ} (z : Pt ℤ) (cs : Fin n → Cell) : dm (tau z cs) = dm cs := by
  simp [dm, tau, shiftC, pdist]

theorem wt_tau {n : ℕ} (ν : ℝ) (z : Pt ℤ) (cs : Fin n → Cell) : wt ν (tau z cs) = wt ν cs := by
  simp [wt, dm_tau]

theorem one_le_wt {n : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (cs : Fin n → Cell) : 1 ≤ wt ν cs := by
  unfold wt
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

theorem wt_mono {n : ℕ} {ν ν' : ℝ} (h : ν ≤ ν') (cs : Fin n → Cell) : wt ν cs ≤ wt ν' cs :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

theorem wt_le_of_dm_le {n m : ℕ} {ν : ℝ} (hν : 0 ≤ ν) {cs : Fin n → Cell} {cs' : Fin m → Cell}
    (h : dm cs ≤ dm cs') : wt ν cs ≤ wt ν cs' :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hν))

/-! ## The norm does not depend on the slot -/

/-- Translate a tuple so that the slot `j` sits where the slot `i` sat, relative to the others. -/
def reslot {n : ℕ} (i j : Fin n) : (Fin n → Cell) ≃ (Fin n → Cell) where
  toFun cs := tau ((cs i).1 - (cs j).1) cs
  invFun cs := tau ((cs j).1 - (cs i).1) cs
  left_inv cs := by
    funext r; simp only [tau, shiftC]; exact Prod.ext (by abel_nf) rfl
  right_inv cs := by
    funext r; simp only [tau, shiftC]; exact Prod.ext (by abel_nf) rfl

theorem Nm_indep {n : ℕ} (ν : ℝ) {f : En n} (hf : TIe f) (i j : Fin n) : Nm ν i f = Nm ν j f := by
  unfold Nm
  rw [← (reslot i j).symm.tsum_eq]
  refine tsum_congr fun cs => ?_
  have h1 : (((reslot i j).symm cs) i).1 = (cs j).1 := by
    simp only [reslot, Equiv.coe_fn_symm_mk, tau, shiftC]; abel_nf
  rw [h1]
  split_ifs
  · simp only [reslot, Equiv.coe_fn_symm_mk, wt_tau]; rw [hf]
  · rfl

theorem Nm_mono {n : ℕ} (ν : ℝ) (i : Fin n) {f g : En n} (h : f ≤ g) : Nm ν i f ≤ Nm ν i g :=
  ENNReal.tsum_le_tsum fun cs => by split_ifs; exacts [mul_le_mul_right (h cs) _, le_rfl]

theorem Nm_mono_nu {n : ℕ} {ν ν' : ℝ} (hνν : ν ≤ ν') (i : Fin n) (f : En n) : Nm ν i f ≤ Nm ν' i f :=
  ENNReal.tsum_le_tsum fun cs => by split_ifs; exacts [mul_le_mul_left (wt_mono hνν cs) _, le_rfl]

theorem Nm_add {n : ℕ} (ν : ℝ) (i : Fin n) (f g : En n) :
    Nm ν i (fun cs => f cs + g cs) = Nm ν i f + Nm ν i g := by
  unfold Nm
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun cs => ?_
  split_ifs <;> simp [mul_add]

/-! ## Good majorants compose -/

theorem MOk.comp {n m k : ℕ} {T : En m → En k} {T' : En n → En m} (h : MOk T) (h' : MOk T')
    (l : Fin m) : MOk (T ∘ T') := by
  refine ⟨h.1.comp h'.1, fun f hf => h.2.1 _ (h'.2.1 f hf), fun ν hν => ?_⟩
  obtain ⟨ν₁, hν₁, C₁, hC₁, h₁⟩ := h'.2.2 ν hν
  obtain ⟨ν₂, hν₂, C₂, hC₂, h₂⟩ := h.2.2 ν₁ hν₁
  refine ⟨ν₂, hν₂, C₂ * C₁, ENNReal.mul_ne_top hC₂ hC₁, fun f hf i j => ?_⟩
  refine (h₂ _ (h'.2.1 f hf) l j).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (h₁ f hf i l) _

theorem MOk.add {n m : ℕ} {T T' : En n → En m} (h : MOk T) (h' : MOk T') :
    MOk (fun f cs => T f cs + T' f cs) := by
  refine ⟨fun f g hfg cs => add_le_add (h.1 hfg cs) (h'.1 hfg cs), fun f hf z cs => ?_, fun ν hν => ?_⟩
  · simp only [h.2.1 f hf z cs, h'.2.1 f hf z cs]
  obtain ⟨ν₁, hν₁, C₁, hC₁, h₁⟩ := h.2.2 ν hν
  obtain ⟨ν₂, hν₂, C₂, hC₂, h₂⟩ := h'.2.2 ν hν
  refine ⟨min ν₁ ν₂, lt_min hν₁ hν₂, C₁ + C₂, ENNReal.add_ne_top.2 ⟨hC₁, hC₂⟩, fun f hf i j => ?_⟩
  rw [Nm_add, add_mul]
  exact add_le_add ((Nm_mono_nu (min_le_left _ _) _ _).trans (h₁ f hf i j))
    ((Nm_mono_nu (min_le_right _ _) _ _).trans (h₂ f hf i j))

end YMFlow.M2.Proofs.Curls
