module

public import SigmaModel.Proofs.Tools.AngleGrowth.Iteration
public import SigmaModel.Proofs.Tools.Jet.Products
public import SigmaModel.Defs.Lift.Gaussian

/-!
# Order-dependent derivative budgets for a finite Gaussian inverse
L3965–L3967, L4016 (LiftUncutSmooth).
The geometric derivative rate is retained under iteration.
-/

public section

namespace SigmaModel.Tools

open Bg LiftFlatScore LocDerivative MeasureTheory ProbabilityTheory Set

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A Gaussian angle operator preserves a geometric derivative rate, with a logarithmic
cost uniform through the specified order. -/
theorem gaussianG0_param_rate (A : ℝ) (D M r : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I E : Type*} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (s B R₀ : ℝ) (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → ℝ),
      1 ≤ s → 0 ≤ B → 1 ≤ R₀ → IsOpen S →
      (Fintype.card I : ℝ) ≤ A * s ^ D →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      (∀ w ∈ S, JetAt r m w (A * s ^ M)) →
      (∀ w ∈ S, JetAt r R w (A * s ^ M)) →
      (∀ w ∈ S, ∀ z k, k ≤ r → JetAt k f (w, z) (B * R₀ ^ k)) →
      ∀ i (p : E × (I → ℝ)), p.1 ∈ S → ∀ k ≤ r,
        JetAt k (fun y => gaussianG0 (P y.1) (m y.1) (fun z => f (y.1, z)) y.2 i) p
          (K * B * s ^ ((M + D) * (r + 1)) * R₀ ^ k) := by
  classical
  choose K hK hangle using fun k : ℕ => gaussianG0_param_growth A D M k 0 hA
  let K₀ := 1 + ∑ k ∈ Finset.range (r + 1), K k
  have hK₀ : 0 < K₀ := by
    dsimp [K₀]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun j _ => (hK j).le)
  refine ⟨K₀, hK₀, ?_⟩
  intro I E _ _ _ _ _ s B R₀ S P m R f hs hB hR₀ hS hcard hLaw hm hR hf i p hp k hk
  have hh := hangle k s (B * R₀ ^ k) S P m R f hs (by positivity) hS hcard hLaw
    (fun w hw => ⟨(hm w hw).smooth.of_le (by exact_mod_cast hk),
      fun j hj => (hm w hw).norm_le j (hj.trans hk)⟩)
    (fun w hw => ⟨(hR w hw).smooth.of_le (by exact_mod_cast hk),
      fun j hj => (hR w hw).norm_le j (hj.trans hk)⟩)
    (fun w hw z => by simpa using hf w hw z k hk) i p hp
  simp only [zero_add, pow_zero, mul_one] at hh
  refine hh.mono ?_
  have hKK : K k ≤ K₀ :=
    (Finset.single_le_sum (fun j _ => (hK j).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ K₀ * (B * R₀ ^ k) * s ^ ((M + D) * (r + 1)) := by gcongr
    _ = _ := by ring

/-- The finite scalar inverse preserves a geometric derivative rate through each
iteration. Only the amplitude acquires an order-dependent logarithmic factor. -/
theorem gaussianG0_param_contract_rate (A : ℝ) (D M r a J : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧ ∀ {I E : Type*} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (s B R₀ : ℝ) (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
      (W : E × (I → ℝ) → I → ℝ) (f : E × (I → ℝ) → ℝ),
      1 ≤ s → 0 ≤ B → 1 ≤ R₀ → IsOpen S →
      (Fintype.card I : ℝ) ≤ A * s ^ D →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      (∀ w ∈ S, JetAt r m w (A * s ^ M)) →
      (∀ w ∈ S, JetAt r R w (A * s ^ M)) →
      (∀ i w, w ∈ S → ∀ z k, k ≤ r →
        JetAt k (fun y => W y i) (w, z) (A * s ^ a * R₀ ^ k)) →
      (∀ w ∈ S, ∀ z k, k ≤ r → JetAt k f (w, z) (B * R₀ ^ k)) →
      let T := fun g p => -(∑ i, W p i *
        gaussianG0 (P p.1) (m p.1) (fun z => g (p.1, z)) p.2 i)
      ∀ (p : E × (I → ℝ)), p.1 ∈ S → ∀ k ≤ r,
        JetAt k (T^[J] f) p (K * B * s ^ e * R₀ ^ k) := by
  induction J with
  | zero =>
    refine ⟨1, 0, zero_lt_one, ?_⟩
    intro I E _ _ _ _ _ s B R₀ S P m R W f hs hB hR₀ hS hc hLaw hm hR hW hf T p hp k hk
    simpa using hf p.1 hp p.2 k hk
  | succ J ih =>
    obtain ⟨K, e, hK, hprev⟩ := ih
    obtain ⟨G, hG, hnext⟩ := gaussianG0_param_rate A D M r hA
    let l := (M + D) * (r + 1)
    refine ⟨A * A * G * K * 2 ^ r, D + a + e + l, by positivity, ?_⟩
    intro I E _ _ _ _ _ s B R₀ S P m R W f hs hB hR₀ hS hc hLaw hm hR hW hf T p hp k hk
    have h₀ := hprev s B R₀ S P m R W f hs hB hR₀ hS hc hLaw hm hR hW hf
    have h₁ := hnext s (K * B * s ^ e) R₀ S P m R (T^[J] f) hs
      (by positivity) hR₀ hS hc hLaw hm hR (fun w hw z j hj => h₀ (w,z) hw j hj)
    let g i := fun y : E × (I → ℝ) =>
      gaussianG0 (P y.1) (m y.1) (fun z => (T^[J] f) (y.1, z)) y.2 i
    let U := A * s ^ a
    let V := G * (K * B * s ^ e) * s ^ l
    have hprod (i : I) :
        JetAt k (fun y => W y i * g i y) p (U * V * 2 ^ r * R₀ ^ k) := by
      have hw j (hj : j ≤ k) := hW i p.1 hp p.2 j (hj.trans hk)
      have hg j (hj : j ≤ k) := h₁ i p hp j (hj.trans hk)
      refine ⟨(hw k le_rfl).smooth.mul (hg k le_rfl).smooth, fun j hj => ?_⟩
      have hjet := jetBound_mul_at (hw k le_rfl).smooth (hg k le_rfl).smooth
        (a := U) (c := V) (B := R₀) (D := R₀)
        (fun t ht => (hw t ht).norm_le t le_rfl)
        (fun t ht => (hg t ht).norm_le t le_rfl)
        (by positivity) (by positivity)
      calc
        _ ≤ (U * V) * (R₀ + R₀) ^ j := hjet j hj
        _ = (U * V) * (2 ^ j * R₀ ^ j) := by rw [← mul_pow]; ring_nf
        _ ≤ _ := by
          rw [mul_assoc (U * V)]
          apply mul_le_mul_of_nonneg_left _ (by dsimp [U, V]; positivity)
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (hj.trans hk))
            (pow_le_pow_right₀ hR₀ hj) (by positivity) (by positivity)
    rw [Function.iterate_succ_apply']
    change JetAt k (fun y => -(∑ i, W y i * g i y)) p _
    have hsum := (JetAt.sum Finset.univ fun i _ => hprod i).smul (-1)
    simp only [norm_neg, norm_one, one_mul, neg_smul, one_smul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    refine hsum.mono ?_
    calc
      _ ≤ A * s ^ D * (U * V * 2 ^ r * R₀ ^ k) := by gcongr
      _ = _ := by
        dsimp [U, V, l]
        simp only [pow_add]
        ring

/-- The finite scalar inverse has the same derivative rate as its source and
perturbation score. -/
theorem liftInverseScalar_param_rate (A : ℝ) (D M r a J : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧ ∀ {I E : Type} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (s B R₀ : ℝ) (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
      (W f : E × (I → ℝ) → ℝ),
      1 ≤ s → 0 ≤ B → 1 ≤ R₀ → IsOpen S →
      (Fintype.card I : ℝ) ≤ A * s ^ D →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      (∀ w ∈ S, JetAt r m w (A * s ^ M)) →
      (∀ w ∈ S, JetAt r R w (A * s ^ M)) →
      (∀ i w, w ∈ S → ∀ z k, k ≤ r →
        JetAt k (fun y => coordDeriv i (fun u => W (y.1, u)) y.2)
          (w, z) (A * s ^ a * R₀ ^ k)) →
      (∀ w ∈ S, ∀ z k, k ≤ r → JetAt k f (w, z) (B * R₀ ^ k)) →
      ∀ i (p : E × (I → ℝ)), p.1 ∈ S →
        JetAt r (fun y => liftInverseScalar (P y.1) (m y.1)
          (fun z => W (y.1,z)) (fun z => f (y.1,z)) J y.2 i) p
          (K * B * s ^ e * R₀ ^ r) := by
  classical
  choose K e hK hiter using fun j : ℕ => gaussianG0_param_contract_rate A D M r a j hA
  obtain ⟨G, hG, hangle⟩ := gaussianG0_param_rate A D M r hA
  let t := ∑ j ∈ Finset.range (J + 1), e j
  let K₀ := G * (1 + ∑ j ∈ Finset.range (J + 1), K j)
  have hK₀ : 0 < K₀ := mul_pos hG (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (hK j).le))
  refine ⟨K₀, t + (M + D) * (r + 1), hK₀, ?_⟩
  intro I E _ _ _ _ _ s B R₀ S P m R W f hs hB hR₀ hS hc hLaw hm hR hW hf i p hp
  let T := fun (g : E × (I → ℝ) → ℝ) (p : E × (I → ℝ)) =>
    -(∑ i, coordDeriv i (fun z => W (p.1,z)) p.2 *
    gaussianG0 (P p.1) (m p.1) (fun z => g (p.1,z)) p.2 i)
  have hslice (j : ℕ) (w : E) :
      (fun z => (T^[j] f) (w,z)) =
        (spinInverseStep (P w) (m w) (fun z => W (w,z)))^[j] (fun z => f (w,z)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change -(∑ i, coordDeriv i (fun z => W (w,z)) z *
        gaussianG0 (P w) (m w) (fun z => (T^[j] f) (w,z)) z i) = _
      rw [ih]
      rfl
  have hterm (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
      JetAt r (fun y => gaussianG0 (P y.1) (m y.1)
        (fun z => (T^[j] f) (y.1,z)) y.2 i) p
        (G * (K j * B * s ^ t) * s ^ ((M + D) * (r + 1)) * R₀ ^ r) := by
    have hi := hiter j s B R₀ S P m R
      (fun y i => coordDeriv i (fun z => W (y.1,z)) y.2) f hs hB hR₀ hS hc
      hLaw hm hR hW hf
    refine hangle s (K j * B * s ^ t) R₀ S P m R (T^[j] f)
      hs (by positivity [hK j]) hR₀ hS hc hLaw hm hR
      (fun w hw z k hk => (hi (w,z) hw k hk).mono ?_) i p hp r le_rfl
    have ht : e j ≤ t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
    gcongr
    exact mul_nonneg (hK j).le hB
  have hsum := JetAt.sum (Finset.range (J + 1)) hterm
  have he : (fun y : E × (I → ℝ) => liftInverseScalar (P y.1) (m y.1)
      (fun z => W (y.1,z)) (fun z => f (y.1,z)) J y.2 i) =
      fun y => ∑ j ∈ Finset.range (J + 1), gaussianG0 (P y.1) (m y.1)
        (fun z => (T^[j] f) (y.1,z)) y.2 i := by
    funext y
    simp only [liftInverseScalar, spinInverse, hslice]
  rw [he]
  refine hsum.mono ?_
  simp only [pow_add, K₀]
  have hsumEq : (∑ j ∈ Finset.range (J + 1),
      G * (K j * B * s ^ t) * s ^ ((M + D) * (r + 1)) * R₀ ^ r) =
      G * (∑ j ∈ Finset.range (J + 1), K j) * B *
        (s ^ t * s ^ ((M + D) * (r + 1))) * R₀ ^ r := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsumEq]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

end

end SigmaModel.Tools
