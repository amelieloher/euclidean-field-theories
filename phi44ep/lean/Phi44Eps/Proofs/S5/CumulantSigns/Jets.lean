module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Data.List.OfFn

/-!
# Signed directional derivatives

Multiplying each real directional derivative by the imaginary unit implements
the sign of the imaginary-field Taylor coefficients in paper lines 864–905.
Derivatives along a list retain all directions, including repetitions.
-/

open scoped ContDiff

namespace Phi44Eps.Proofs.CumulantSigns

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A directional derivative with the imaginary-field factor. -/
@[expose] public noncomputable def direction (v : E) (f : E → ℂ) : E → ℂ :=
  fun x => Complex.I * fderiv ℝ f x v

/-- Apply the signed derivatives in the order of the list. -/
@[expose] public noncomputable def jet : List E → (E → ℂ) → E → ℂ
  | [], f => f
  | v :: l, f => jet l (direction v f)

/-- A Taylor coefficient is a nonnegative real number. -/
@[expose] public def NonnegReal (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im = 0

/-- All signed directional derivatives of order at most `n` in the given directions
are nonnegative real numbers at zero. -/
@[expose] public def PositiveJets (A : Set E) (n : ℕ) (f : E → ℂ) : Prop :=
  ∀ l : List E, l.length ≤ n → (∀ v ∈ l, v ∈ A) → NonnegReal (jet l f 0)

public theorem NonnegReal.add {z w : ℂ} (hz : NonnegReal z) (hw : NonnegReal w) : NonnegReal (z + w) :=
  ⟨add_nonneg hz.1 hw.1, by simp only [Complex.add_im, hz.2, hw.2, add_zero]⟩

public theorem NonnegReal.mul {z w : ℂ} (hz : NonnegReal z) (hw : NonnegReal w) : NonnegReal (z * w) :=
  ⟨by simpa only [Complex.mul_re, hz.2, hw.2, mul_zero, sub_zero] using mul_nonneg hz.1 hw.1,
    by simp only [Complex.mul_im, hz.2, hw.2, mul_zero, zero_mul, add_zero]⟩

public theorem direction_smooth (v : E) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (direction v f) :=
  contDiff_const.mul ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

public theorem direction_zero_arg (f : E → ℂ) : direction (0 : E) f = 0 := by
  ext x
  simp [direction]

public theorem direction_const (v : E) (z : ℂ) : direction v (fun _ => z) = 0 := by
  ext x
  simp [direction]

public theorem direction_add (v : E) {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    direction v (f + g) = direction v f + direction v g := by
  funext x
  have ha := (hf.differentiable (by simp) x).hasFDerivAt.add (hg.differentiable (by simp) x).hasFDerivAt
  simp only [direction, ha.fderiv, add_apply, Pi.add_apply, mul_add]

public theorem direction_mul (v : E) {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    direction v (f * g) = direction v f * g + f * direction v g := by
  funext x
  have ha := (hf.differentiable (by simp) x).hasFDerivAt.mul (hg.differentiable (by simp) x).hasFDerivAt
  simp only [direction, ha.fderiv, add_apply, smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
  ring

public theorem direction_exp (v : E) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    direction v (Complex.exp ∘ f) = (Complex.exp ∘ f) * direction v f := by
  funext x
  have ha := ((Complex.hasDerivAt_exp (f x)).hasFDerivAt.restrictScalars ℝ).comp x
    (hf.differentiable (by simp) x).hasFDerivAt
  simp only [direction, ha.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, Pi.mul_apply, Function.comp_apply, smul_eq_mul]
  ring

public theorem direction_comm (v w : E) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    direction v (direction w f) = direction w (direction v f) := by
  funext x
  have hfd := hf.fderiv_right (m := ∞) (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := hfd.differentiable (by simp) x
  have he (z : E) : fderiv ℝ (direction z f) x =
      Complex.I • (fderiv ℝ (fderiv ℝ f) x).flip z := by
    change fderiv ℝ (fun y => Complex.I * fderiv ℝ f y z) x = _
    rw [fderiv_const_mul (hd.clm_apply (differentiableAt_const z)),
      fderiv_clm_apply hd (differentiableAt_const z)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  rw [direction, direction, he v, he w]
  simp only [smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hf.contDiffAt.isSymmSndFDerivAt (by simp) v w]

public theorem jet_zero (l : List E) : jet l (0 : E → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [jet, show direction v (0 : E → ℂ) = 0 from direction_const v 0, ih]

public theorem jet_add (l : List E) {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    jet l (f + g) = jet l f + jet l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons v l ih =>
    simp only [jet, direction_add v hf hg, ih (direction_smooth v hf) (direction_smooth v hg)]

public theorem jet_const_mul (l : List E) (c : ℂ) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    jet l ((fun _ => c) * f) = (fun _ => c) * jet l f := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    rw [jet, direction_mul v contDiff_const hf, direction_const, zero_mul, zero_add, ih (direction_smooth v hf), jet]

public theorem jet_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List E) (L : E →L[ℝ] F) {f : F → ℂ} (hf : ContDiff ℝ ∞ f) :
    jet l (f ∘ L) = jet (l.map L) f ∘ L := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    have hd : direction v (f ∘ L) = direction (L v) f ∘ L := by
      funext x
      have hh := ((hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
      simp only [direction, hh, ContinuousLinearMap.comp_apply, Function.comp_apply]
    simp only [jet, List.map_cons, hd, ih (direction_smooth _ hf)]

public theorem jet_eq_zero_of_mem_zero (l : List E) {f : E → ℂ} (h : 0 ∈ l) :
    jet l f = 0 := by
  induction l generalizing f with
  | nil => simp at h
  | cons v l ih =>
    rcases List.mem_cons.1 h with rfl | hl
    · rw [jet, direction_zero_arg, jet_zero]
    · exact ih hl

public theorem jet_const_of_ne_nil {l : List E} (h : l ≠ []) (z : ℂ) :
    jet l (fun _ => z) = 0 := by
  cases l with
  | nil => exact (h rfl).elim
  | cons v l => rw [jet, direction_const, jet_zero]

public theorem jet_iterated (n : ℕ) (m : Fin n → E) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (x : E) :
    jet (List.ofFn m).reverse f x = Complex.I ^ n * iteratedFDeriv ℝ n f x m := by
  induction n generalizing f with
  | zero => simp [jet]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_concat, jet, ih _ (direction_smooth _ hf),
      iteratedFDeriv_succ_apply_right, pow_succ]
    have hfd := hf.fderiv_right (m := ∞) (by simp)
    have h (u : E) : ContDiff ℝ ∞ (fun t => fderiv ℝ f t u) := hfd.clm_apply contDiff_const
    have hc := iteratedFDeriv_clm_apply_const_apply hfd (by simp : (n : ℕ∞ω) ≤ ∞)
      (x := x) (u := m (Fin.last n)) (m := Fin.init m)
    have he (u : E) := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (x := x) (a := Complex.I)
      ((h u).contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    change Complex.I ^ n * iteratedFDeriv ℝ n (Complex.I • (fun t => fderiv ℝ f t (m (Fin.last n)))) x (Fin.init m) = _
    rw [he, smul_apply, hc, smul_eq_mul]
    ring

public theorem PositiveJets.mono {A : Set E} {n m : ℕ} {f : E → ℂ} (h : PositiveJets A n f) (hm : m ≤ n) :
    PositiveJets A m f := fun l hl hA => h l (hl.trans hm) hA

public theorem PositiveJets.direction {A : Set E} {n : ℕ} {f : E → ℂ}
    (h : PositiveJets A (n + 1) f) {v : E} (hv : v ∈ A) : PositiveJets A n (direction v f) :=
  fun l hl hA => h (v :: l) (Nat.succ_le_succ hl) fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hv
    · exact hA w hw

public theorem PositiveJets.add {A : Set E} {n : ℕ} {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : PositiveJets A n f) (h' : PositiveJets A n g) : PositiveJets A n (f + g) := by
  intro l hl hA
  rw [jet_add l hf hg]
  exact (h l hl hA).add (h' l hl hA)

public theorem PositiveJets.const {A : Set E} (n : ℕ) {z : ℂ} (h : NonnegReal z) :
    PositiveJets A n (fun _ => z) := by
  rintro (_ | ⟨v, l⟩) _ _
  · exact h
  · rw [jet, direction_const, jet_zero]
    exact ⟨le_rfl, rfl⟩

public theorem PositiveJets.mul {A : Set E} {n : ℕ} {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : PositiveJets A n f) (h' : PositiveJets A n g) : PositiveJets A n (f * g) := by
  induction n generalizing f g with
  | zero =>
    intro l hl _
    have hl₀ : l = [] := List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hl)
    subst l
    exact (h [] (by simp) (by simp)).mul (h' [] (by simp) (by simp))
  | succ n ih =>
    rintro (_ | ⟨v, l⟩) hl hA
    · exact (h [] hl hA).mul (h' [] hl hA)
    · have hlen : l.length ≤ n := Nat.le_of_succ_le_succ hl
      have hv : v ∈ A := hA v List.mem_cons_self
      have hA' (w : E) (hw : w ∈ l) : w ∈ A := hA w (List.mem_cons_of_mem _ hw)
      rw [jet, direction_mul v hf hg]
      exact PositiveJets.add ((direction_smooth v hf).mul hg) (hf.mul (direction_smooth v hg))
        (ih (direction_smooth v hf) hg (h.direction hv) (h'.mono (Nat.le_succ n)))
        (ih hf (direction_smooth v hg) (h.mono (Nat.le_succ n)) (h'.direction hv)) l hlen hA'

public theorem PositiveJets.mul_vanishing {A : Set E} {n : ℕ} {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ l : List E, l.length < n → (∀ v ∈ l, v ∈ A) → NonnegReal (jet l f 0))
    (h' : PositiveJets A n g) (hg₀ : g 0 = 0) : PositiveJets A n (f * g) := by
  induction n generalizing f g with
  | zero =>
    intro l hl _
    have he : l = [] := List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hl)
    subst l
    change NonnegReal (f 0 * g 0)
    rw [hg₀, mul_zero]
    exact ⟨le_rfl, rfl⟩
  | succ n ih =>
    rintro (_ | ⟨v, l⟩) hl hA
    · change NonnegReal (f 0 * g 0)
      rw [hg₀, mul_zero]
      exact ⟨le_rfl, rfl⟩
    · have hlen : l.length ≤ n := Nat.le_of_succ_le_succ hl
      have hv : v ∈ A := hA v List.mem_cons_self
      have hA' (w : E) (hw : w ∈ l) : w ∈ A := hA w (List.mem_cons_of_mem _ hw)
      have hd : ∀ l : List E, l.length < n → (∀ w ∈ l, w ∈ A) → NonnegReal (jet l (CumulantSigns.direction v f) 0) := by
        intro s hs hAs
        refine h (v :: s) (Nat.succ_lt_succ hs) fun w hw => ?_
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hv
        · exact hAs w hw
      rw [jet, direction_mul v hf hg]
      exact PositiveJets.add ((direction_smooth v hf).mul hg) (hf.mul (direction_smooth v hg))
        (ih (direction_smooth v hf) hg hd (h'.mono (Nat.le_succ n)) hg₀)
        (PositiveJets.mul hf (direction_smooth v hg) (fun s hs => h s (Nat.lt_succ_of_le hs)) (h'.direction hv)) l hlen hA'

public theorem PositiveJets.exp {A : Set E} {n : ℕ} {f : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : PositiveJets A n f) : PositiveJets A n (Complex.exp ∘ f) := by
  have hfexp : ContDiff ℝ ∞ (Complex.exp ∘ f) := ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp hf
  have h0 : NonnegReal (Complex.exp (f 0)) := by
    have him := (h [] (by simp) (by simp)).2
    change (f 0).im = 0 at him
    have he : f 0 = ((f 0).re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [he, ← Complex.ofReal_exp]
    exact ⟨(Real.exp_pos (f 0).re).le, Complex.ofReal_im _⟩
  induction n generalizing f with
  | zero =>
    intro l hl _
    have he : l = [] := List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hl)
    subst l
    exact h0
  | succ n ih =>
    rintro (_ | ⟨v, l⟩) hl hA
    · exact h0
    · have hlen : l.length ≤ n := Nat.le_of_succ_le_succ hl
      have hv : v ∈ A := hA v List.mem_cons_self
      rw [jet, direction_exp v hf]
      exact PositiveJets.mul hfexp (direction_smooth v hf)
        (ih hf (h.mono (Nat.le_succ n)) hfexp h0) (h.direction hv) l hlen fun w hw => hA w (List.mem_cons_of_mem _ hw)

end Phi44Eps.Proofs.CumulantSigns
