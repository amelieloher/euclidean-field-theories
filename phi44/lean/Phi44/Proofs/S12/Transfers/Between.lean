module

public import Phi44.Proofs.S12.Transfers.Operators
public import Phi44.Proofs.S12.Transfers.Expansion

/-!
# Transfers indexed by their two endpoints

Paper lines 4080–4086 use products indexed by the earlier and later
levels. These lemmas relate that notation to the lag-indexed operations.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Phi44.Proofs.Transfers

variable (Ch : ObservationChain)

/-- Nonnegative conditional mean indexed by its two endpoints. -/
@[expose] public noncomputable def condBetween (p q : ℕ) (h : p ≤ q) (hq : q ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide p) → ℝ≥0∞) (z : TorusField (Ch.extSide q)) : ℝ≥0∞ :=
  Ch.condSqUp p (q - p) (by omega) F (castField (congrArg Ch.extSide (Nat.add_sub_of_le h).symm) z)

public theorem condBetween_lag (p d : ℕ) (h : p + d ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide p) → ℝ≥0∞) (z : TorusField (Ch.extSide (p + d))) :
    condBetween Ch p (p + d) (by omega) h F z = Ch.condSqUp p d h F z := by
  have hh (k : ℕ) (he : p + d = p + k) :
      Ch.condSqUp p k (by omega) F (castField (congrArg Ch.extSide he) z) = Ch.condSqUp p d h F z := by
    obtain rfl : k = d := by omega
    rfl
  exact hh _ (Nat.add_sub_of_le (by omega : p ≤ p + d)).symm

public theorem condBetween_same (p : ℕ) (h : p ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide p) → ℝ≥0∞) (z : TorusField (Ch.extSide p)) :
    condBetween Ch p p le_rfl h F z = F z := by
  exact condBetween_lag Ch p 0 h F z

public theorem condBetween_succ (p q : ℕ) (h : p ≤ q) (hq : q + 1 ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide p) → ℝ≥0∞) (z : TorusField (Ch.extSide (q + 1))) :
    condBetween Ch p (q + 1) (by omega) hq F z =
      ∫⁻ x, condBetween Ch p q h (by omega) F x ∂Ch.stepLaw q (by omega) z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show condBetween Ch p (p + d + 1) _ hq F z = Ch.condSqUp p (d + 1) (by omega) F z
    from condBetween_lag Ch p (d + 1) _ F z, ObservationChain.condSqUp]
  exact lintegral_congr fun x => (condBetween_lag Ch p d _ F x).symm

public theorem condBetween_mono (p q : ℕ) (h : p ≤ q) (hq : q ≤ Ch.M + 1) :
    Monotone (condBetween Ch p q h hq) := by
  intro F G hFG z
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    change condBetween Ch p p le_rfl _ F z ≤ condBetween Ch p p le_rfl _ G z
    rw [condBetween_same, condBetween_same]
    exact hFG z
  | succ d ih =>
    change condBetween Ch p (p + d + 1) _ hq F z ≤ condBetween Ch p (p + d + 1) _ hq G z
    rw [condBetween_succ Ch p (p + d) (by omega) hq, condBetween_succ Ch p (p + d) (by omega) hq]
    exact lintegral_mono (ih (by omega) (by omega))

public theorem condBetween_mul (p q : ℕ) (h : p ≤ q) (hq : q ≤ Ch.M + 1)
    (K : ℝ≥0∞) (hK : K ≠ ∞)
    (F : TorusField (Ch.extSide p) → ℝ≥0∞) (z : TorusField (Ch.extSide q)) :
    condBetween Ch p q h hq (fun x => K * F x) z = K * condBetween Ch p q h hq F z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    change condBetween Ch p p le_rfl _ (fun x => K * F x) z = K * condBetween Ch p p le_rfl _ F z
    rw [condBetween_same, condBetween_same]
  | succ d ih =>
    change condBetween Ch p (p + d + 1) _ hq (fun x => K * F x) z =
      K * condBetween Ch p (p + d + 1) _ hq F z
    rw [condBetween_succ Ch p (p + d) (by omega) hq,
      condBetween_succ Ch p (p + d) (by omega) hq,
      ← lintegral_const_mul' _ _ hK]
    exact lintegral_congr (ih (by omega) (by omega))

public theorem condBetween_comp (p q r : ℕ) (hp : p ≤ q) (hq : q ≤ r) (hr : r ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide p) → ℝ≥0∞) (z : TorusField (Ch.extSide r)) :
    condBetween Ch q r hq hr (condBetween Ch p q hp (by omega) F) z =
      condBetween Ch p r (hp.trans hq) hr F z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  induction d with
  | zero =>
    change condBetween Ch q q le_rfl _ (condBetween Ch p q hp _ F) z = condBetween Ch p q hp _ F z
    rw [condBetween_same]
  | succ d ih =>
    change condBetween Ch q (q + d + 1) _ hr (condBetween Ch p q hp _ F) z =
      condBetween Ch p (q + d + 1) _ hr F z
    rw [condBetween_succ Ch q (q + d) (by omega) hr,
      condBetween_succ Ch p (q + d) (by omega) hr]
    exact lintegral_congr (ih (by omega) (by omega))

/-- The normalized row transfer, indexed by its two endpoints. -/
@[expose] public noncomputable def rowBetween (J : Ch.LinkFamily) (p q : ℕ)
    (h : p ≤ q) (hq : q ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide p) → TorusSite (Ch.extSide p) → ℂ)
    (z : TorusField (Ch.extSide q)) (y : TorusSite (Ch.extSide q)) : ℂ :=
  let he := congrArg Ch.extSide (Nat.add_sub_of_le h).symm
  (↑(Ch.extEll p / Ch.extEll q) : ℂ) * Ch.linkUp J p (q - p) (by omega)
    (fun x (_ : Unit) => F x) (castField he z) () (castSite he y)

public theorem rowBetween_lag (J : Ch.LinkFamily) (p d : ℕ) (h : p + d ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide p) → TorusSite (Ch.extSide p) → ℂ)
    (z : TorusField (Ch.extSide (p + d))) (y : TorusSite (Ch.extSide (p + d))) :
    rowBetween Ch J p (p + d) (by omega) h F z y =
      (↑(Ch.extEll p / Ch.extEll (p + d)) : ℂ) * Ch.linkUp J p d h (fun x (_ : Unit) => F x) z () y := by
  have hh (k : ℕ) (he : p + d = p + k) :
      Ch.linkUp J p k (by omega) (fun x (_ : Unit) => F x)
        (castField (congrArg Ch.extSide he) z) () (castSite (congrArg Ch.extSide he) y) =
      Ch.linkUp J p d h (fun x (_ : Unit) => F x) z () y := by
    obtain rfl : k = d := by omega
    rfl
  exact congrArg ((↑(Ch.extEll p / Ch.extEll (p + d)) : ℂ) * ·)
    (hh _ (Nat.add_sub_of_le (by omega : p ≤ p + d)).symm)

public theorem rowBetween_same (J : Ch.LinkFamily) (p : ℕ) (h : p ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide p) → TorusSite (Ch.extSide p) → ℂ) :
    rowBetween Ch J p p le_rfl h F = F := by
  funext z y
  have hh := rowBetween_lag Ch J p 0 h F z y
  simp only [Nat.add_zero, div_self (extEll_pos Ch p).ne', Complex.ofReal_one, one_mul,
    ObservationChain.linkUp] at hh
  exact hh

public theorem rowBetween_succ (J : Ch.LinkFamily) (p q : ℕ) (h : p ≤ q) (hq : q + 1 ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide p) → TorusSite (Ch.extSide p) → ℂ)
    (z : TorusField (Ch.extSide (q + 1))) (y : TorusSite (Ch.extSide (q + 1))) :
    rowBetween Ch J p (q + 1) (by omega) hq F z y =
      (↑(Ch.extEll q / Ch.extEll (q + 1)) : ℂ) * rowStep Ch J q (by omega)
        (rowBetween Ch J p q h (by omega) F) z y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show rowBetween Ch J p (p + d + 1) _ hq F z y =
      (↑(Ch.extEll p / Ch.extEll (p + d + 1)) : ℂ) *
        Ch.linkUp J p (d + 1) (by omega) (fun x (_ : Unit) => F x) z () y
    from rowBetween_lag Ch J p (d + 1) _ F z y,
    ObservationChain.linkUp, ObservationChain.linkStepExt, rowStep]
  let c : ℂ := ↑(Ch.extEll p / Ch.extEll (p + d))
  let I (x : TorusField (Ch.extSide (p + d))) :=
    ∑ u, (J (p + d) z x u y : ℂ) * Ch.linkUp J p d (by omega) (fun ψ (_ : Unit) => F ψ) x () u
  have he (x : TorusField (Ch.extSide (p + d))) :
      act (J (p + d) z x)ᵀ (rowBetween Ch J p (p + d) (by omega) (by omega) F x) y = c * I x := by
    simp only [act, Matrix.transpose_apply, rowBetween_lag, I, c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [show (fun x => act (J (p + d) z x)ᵀ (rowBetween Ch J p (p + d) h (by omega) F x) y) =
    (fun x => c * I x) from funext he, integral_const_mul, ← mul_assoc]
  dsimp only [c]
  rw [← Complex.ofReal_mul]
  have hscale : Ch.extEll (p + d) / Ch.extEll (p + d + 1) * (Ch.extEll p / Ch.extEll (p + d)) =
      Ch.extEll p / Ch.extEll (p + d + 1) := by
    field_simp [(extEll_pos Ch (p + d)).ne', (extEll_pos Ch (p + d + 1)).ne']
  rw [hscale]

end Phi44.Proofs.Transfers
