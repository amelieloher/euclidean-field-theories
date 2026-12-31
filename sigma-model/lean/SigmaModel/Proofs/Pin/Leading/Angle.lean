module

public import SigmaModel.Proofs.Lift.VectorPatch.Angle
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Affine
public import SigmaModel.Proofs.Lift.GaussianBounds.VectorWindow
public import SigmaModel.Proofs.Lift.InverseVectorError.Operators

/-! Linear and localized vector angle estimates for PinTensorLeading, L4463–L4483. -/

public section

namespace SigmaModel.PinLeading

open Bg Bg.Homotopy LiftVectorPatchTools Matrix MeasureTheory Finset
open scoped Matrix

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Linearity of the vector angle homotopy on polynomial-jet fields. -/
theorem angle_sub (P : Matrix I I ℝ) (m : I → ℝ) (F G : (I → ℝ) → I → ℝ)
    (hF : ∀ j, HasPolynomialJets (fun z => F z j))
    (hG : ∀ j, HasPolynomialJets (fun z => G z j)) (z : I → ℝ) (i j : I) :
    gaussianG1 P m (fun y => F y - G y) z i j =
      gaussianG1 P m F z i j - gaussianG1 P m G z i j := by
  have hsub (j : I) : HasPolynomialJets (fun y => (F y - G y) j) :=
    jets_sub (hF j) (hG j)
  have hw (i j : I) :
      weightedAngle P m Real.cos (fun y => (F y - G y) j) z i =
      weightedAngle P m Real.cos (fun y => F y j) z i -
        weightedAngle P m Real.cos (fun y => G y j) z i := by
    let a : Bool → ℝ := fun b => if b then 1 else -1
    let f : Bool → (I → ℝ) → ℝ := fun b y => if b then F y j else G y j
    have hf (b : Bool) : HasPolynomialJets (f b) := by
      cases b <;> simp [f, hF, hG]
    have he : (fun y => (F y - G y) j) = fun y => ∑ b, a b * f b y := by
      funext y
      simp [a, f]
      ring
    rw [he, weightedAngle_sum P m z _ Real.continuous_cos a f hf i]
    simp [a, f]
    ring
  rw [gaussianG1_weighted _ _ _ hsub, gaussianG1_weighted _ _ _ hF,
    gaussianG1_weighted _ _ _ hG, hw, hw]
  ring

/-- Subtracting any coordinate-independent field before the vector inverse leaves its
value unchanged, including every positive perturbation iterate. -/
theorem inverse_sub_const (P : Matrix I I ℝ) (m : I → ℝ)
    (hP : P.PosDef) (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ)
    (hF : ∀ j, HasPolynomialJets (fun z => F z j))
    (a : I → ℝ) (J : ℕ) (z : I → ℝ) (i j : I) :
    liftInverseVector P m W (fun y => F y - a) J z i j =
      liftInverseVector P m W F J z i j := by
  have hangle (z : I → ℝ) (i j : I) :
      gaussianG1 P m (fun y => F y - a) z i j = gaussianG1 P m F z i j := by
    rw [angle_sub P m F (fun _ => a) hF (fun i => jets_const (a i))]
    have h := GaussianHomotopyAffine.proof P (0 : Matrix I I ℝ) m a z hP i j
    simp at h
    rw [h, sub_zero]
  have hiter (k : ℕ) :
      gaussianG1 P m ((liftInverseVectorStep P m W)^[k] (fun y => F y - a)) =
        gaussianG1 P m ((liftInverseVectorStep P m W)^[k] F) := by
    induction k with
    | zero => funext z i j; exact hangle z i j
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      congr 1
      funext y l
      change -(∑ k', coordDeriv k' W y * gaussianG1 P m
        ((liftInverseVectorStep P m W)^[k] (fun t => F t - a)) y k' l) = _
      rw [ih]
      rfl
  unfold liftInverseVector
  simp only [hiter]

end

end SigmaModel.PinLeading

namespace SigmaModel.LiftInverseVectorError.GaussianContext

open Bg Bg.Homotopy Filter Set Finset

noncomputable section

variable {G : GaussianContext}
local instance (x : G.X) : Fintype (G.I x) := G.finite x
local instance (x : G.X) : DecidableEq (G.I x) := G.dec x

/-- Transfer a localized exponential-rate bound through the vector angle homotopy. -/
theorem Window.angle1 {f : G.Vector} {p q u v : ℝ}
    (hf : Growth f p) (h : Window f v q) (hu : 45 < u) (huv : u < v) :
    Window (angle1 f) u q := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨A, hA⟩ := exists_nat_ge (p + 1)
  let B := max 1 G.B
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨K, δ, hK, hδ, s₀, hs₀, H⟩ :=
    LiftGaussianVectorWindow.proof G.C B G.D A a 0 u v G.hC hB hu huv
  intro ε hε
  filter_upwards [ha 1 zero_lt_one, h (ε / 2) (by positivity), G.eventually_scale_ge s₀,
    G.polynomial_absorb (2 * K) 0 (show 0 < ε / 2 by positivity),
    G.eventually_scale_ge (max 1 (-(q + ε / 2) / δ))] with x hx hy hs hk ht z hz j
  have hglobal (i : G.I x) (k : ℕ) (hk : k ≤ 0) (z : G.I x → ℝ) :
      ‖iteratedFDeriv ℝ k (fun y => f x y i) z‖ ≤
        B * Real.exp (A * G.s x) * (1 + ‖z‖) ^ a := by
    have : k = 0 := by omega
    subst k
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    refine (hx z i).trans ?_
    have hB1 : 1 ≤ B := le_max_left _ _
    calc
      _ ≤ Real.exp (A * G.s x) * (1 + ‖z‖) ^ a := by gcongr; linarith [G.hs x]
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hB1
  have hlocal (i : G.I x) : LiftJetLe 0 {z | ‖z‖ ≤ G.s x ^ v}
      (Real.exp ((q + ε / 2) * G.s x)) (fun y => f x y i) :=
    ⟨(hf.jets x i).1.contDiffOn.of_le (by simp), fun k hk z hz => by
      have : k = 0 := by omega
      subst k
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hy z hz i⟩
  have hc := (H (G.s x) (Real.exp ((q + ε / 2) * G.s x)) (G.P x) (G.m x)
    (f x) hs (Real.exp_pos _).le (G.hP x) (G.hdiag x)
    ((G.hcard x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity [G.hs x])))
    ((G.hm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity [G.hs x])))
    (hf.jets x) hglobal hlocal j.1 j.2).2 0 le_rfl z hz
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hc
  have htail : -δ * G.s x ^ 2 ≤ (q + ε / 2) * G.s x := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans ht)
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ G.s x by linarith [G.hs x])]
  have hk' : 2 * K ≤ Real.exp ((ε / 2) * G.s x) := by simpa using hk
  refine hc.trans ?_
  calc
    _ ≤ K * Real.exp ((q + ε / 2) * G.s x) + K * Real.exp ((q + ε / 2) * G.s x) := by
      gcongr
    _ = (2 * K) * Real.exp ((q + ε / 2) * G.s x) := by ring
    _ ≤ Real.exp ((ε / 2) * G.s x) * Real.exp ((q + ε / 2) * G.s x) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Each positive score contraction improves the window rate by one. -/
theorem Window.iterate1 {w f : G.Vector} {p q u v : ℝ}
    (hw : Growth w (-1)) (hf : Growth f p) (h : ℕ)
    (hsmall : Window f v q) (hu : 45 < u) (huv : u < v) :
    Window ((T1 w)^[h] f) u (q - h) := by
  induction h generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero]
    intro ε hε
    filter_upwards [hsmall ε hε] with x hx z hz j
    exact hx z (hz.trans (Real.rpow_le_rpow_of_exponent_le (G.hs x) huv.le)) j
  | succ h ih =>
    let mid := (u + v) / 2
    have hm : 45 < mid := by dsimp [mid]; linarith
    have hm' : mid < v := by dsimp [mid]; linarith
    have hm'' : u < mid := by dsimp [mid]; linarith
    have ha := (ih hm hm').angle1 (hw.iterate1 hf h) hu hm''
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    have hh := ((hw.window u).contract ha).neg
    change Window (fun x z j => -GaussianContext.contract w
      (GaussianContext.angle1 ((T1 w)^[h] f)) x z j) u _
    rwa [show q - (↑h + 1) = -1 + (q - ↑h) by ring]

/-- Preserve the exact factor of a polynomially weighted exponential bound on the inner
box. The contribution of the global envelope outside the outer box is Gaussian-small. -/
theorem angle1_precise {f : G.Vector} {p q u v : ℝ}
    (hf : Growth f p) (hu : 45 < u) (huv : u < v) (K : ℝ) (r : ℕ) (hK : 0 ≤ K)
    (h : ∀ᶠ x in G.eventually, ∀ z, ‖z‖ ≤ G.s x ^ v → ∀ i,
      |f x z i| ≤ K * G.s x ^ r * Real.exp (q * G.s x)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in G.eventually, ∀ z, ‖z‖ ≤ G.s x ^ u → ∀ i j,
      |angle1 f x z (i,j)| ≤ B * G.s x ^ r * Real.exp (q * G.s x) := by
  obtain ⟨a, ha⟩ := hf.bound
  obtain ⟨A, hA⟩ := exists_nat_ge (p + 1)
  let B := max 1 G.B
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨L, δ, hL, hδ, s₀, hs₀, H⟩ :=
    LiftGaussianVectorWindow.proof G.C B G.D A a 0 u v G.hC hB hu huv
  refine ⟨L * (K + 1), by positivity, ?_⟩
  filter_upwards [ha 1 zero_lt_one, h, G.eventually_scale_ge s₀,
    G.eventually_scale_ge (max 1 (-q / δ))] with x hx hy hs ht z hz i j
  have hglobal (i : G.I x) (k : ℕ) (hk : k ≤ 0) (z : G.I x → ℝ) :
      ‖iteratedFDeriv ℝ k (fun y => f x y i) z‖ ≤
        B * Real.exp (A * G.s x) * (1 + ‖z‖) ^ a := by
    have : k = 0 := by omega
    subst k
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    refine (hx z i).trans ?_
    calc
      _ ≤ Real.exp (A * G.s x) * (1 + ‖z‖) ^ a := by gcongr; linarith [G.hs x]
      _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  let η := K * G.s x ^ r * Real.exp (q * G.s x)
  have hlocal (i : G.I x) : LiftJetLe 0 {z | ‖z‖ ≤ G.s x ^ v} η
      (fun y => f x y i) :=
    ⟨(hf.jets x i).1.contDiffOn.of_le (by simp), fun k hk z hz => by
      have : k = 0 := by omega
      subst k
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hy z hz i⟩
  have hc := (H (G.s x) η (G.P x) (G.m x) (f x) hs
    (by dsimp [η]; positivity [G.hs x]) (G.hP x) (G.hdiag x)
    ((G.hcard x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity [G.hs x])))
    ((G.hm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity [G.hs x])))
    (hf.jets x) hglobal hlocal i j).2 0 le_rfl z hz
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hc
  have htail : -δ * G.s x ^ 2 ≤ q * G.s x := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans ht)
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ G.s x by linarith [G.hs x])]
  refine hc.trans ?_
  calc
    _ ≤ L * η + L * Real.exp (q * G.s x) := by gcongr
    _ ≤ L * η + L * (G.s x ^ r * Real.exp (q * G.s x)) := by
      gcongr
      exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (G.hs x))
    _ = _ := by dsimp [η]; ring

/-- The positive terms of the vector inverse, when the source is polynomially bounded
on the outer box, have at least one inverse-strength factor up to an exponential loss. -/
theorem positive_terms {w f : G.Vector} {p u v : ℝ}
    (hw : Growth w (-1)) (hf : Growth f p) (hsmall : Window f v 0)
    (hu : 45 < u) (huv : u < v) (J : ℕ) :
    Window (fun x z j => ∑ k ∈ range J, angle1 ((T1 w)^[k + 1] f) x z j) u (-1) := by
  apply Window.sum_finset
  intro k _
  let mid := (u + v) / 2
  have hm : 45 < mid := by dsimp [mid]; linarith
  have hm' : mid < v := by dsimp [mid]; linarith
  have hm'' : u < mid := by dsimp [mid]; linarith
  exact (((hsmall.iterate1 hw hf (k + 1) hm hm').angle1
    (hw.iterate1 hf (k + 1)) hu hm'').mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))

end

end SigmaModel.LiftInverseVectorError.GaussianContext
