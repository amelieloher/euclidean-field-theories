module

public import SigmaModel.Proofs.Exp.LogTuples.Envelope
public import SigmaModel.Proofs.Exp.Joining.Proof

/-!
# Absolute site sums of background tuple envelopes (LogTupleBounds, L1703–L1712, L1729–L1739)
-/

public section

open scoped Classical

namespace SigmaModel.ExpLogTuples

open Finset Bg.Polymer

variable {𝕜 G Λ : Type} [RCLike 𝕜] [AddCommGroup G] {n : ℕ}
variable {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ}

private noncomputable def baseSupp (S : Selections 𝕜 n G Λ) (C : Finset Λ) : Finset G :=
  if S.IsBase C then S.support C else {0}

private noncomputable def activity (S : Selections 𝕜 n G Λ) (T : Periods G)
    (r M m : ℕ) (Q X : ℝ) (a : Λ → ℝ) (C : Finset Λ) : ℝ :=
  if S.IsBase C then 2 * baseBound S T r M Q X m a C else 0

private theorem baseSupp_nonempty (hS : S.IsLocal T u) (C : Finset Λ) :
    (baseSupp S C).Nonempty := by
  unfold baseSupp
  split
  · exact base_support_nonempty hS ‹_›
  · simp

private theorem activity_nonneg {r M m : ℕ} {Q X : ℝ} {a : Λ → ℝ}
    (hQ : 0 ≤ Q) (hX : 0 ≤ X) (ha : ∀ l, 0 ≤ a l) (C : Finset Λ) :
    0 ≤ activity S T r M m Q X a C := by
  unfold activity
  split
  · exact mul_nonneg (by norm_num) (baseBound_nonneg r M m a hQ hX ha C)
  · exact le_rfl

private theorem baseBound_le {r M m : ℕ} {Q X : ℝ} {a : Λ → ℝ}
    (hQ : 0 ≤ Q) (hX : 1 ≤ X) (ha : ∀ l, 0 ≤ a l)
    (hload : ∀ P : Finset G, 1 ≤ T.load M P) {C : Finset Λ} (hC : S.IsBase C) :
    2 * baseBound S T r M Q X m a C ≤
      (2 * (r + 1) * 2 ^ m * Q * X ^ m) *
        (∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l := by
  let H := ∑ l ∈ C, (T.load M (S.supp l) : ℝ)
  obtain ⟨⟨l, hl⟩⟩ := hC.1.nonempty
  have hH : 1 ≤ H := by
    have hl' : (1 : ℝ) ≤ T.load M (S.supp l) := by exact_mod_cast hload (S.supp l)
    exact hl'.trans (single_le_sum (f := fun l => (T.load M (S.supp l) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hl)
  have hXH : X + H ≤ 2 * X * H := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hH)]
  have hp := pow_le_pow_left₀ (show 0 ≤ X + H by linarith) hXH m
  unfold baseBound
  change 2 * (↑(r + 1 : ℕ) * (Q * (X + H) ^ m * ∏ l ∈ C, a l)) ≤ _
  calc
    _ ≤ 2 * (↑(r + 1 : ℕ) * (Q * (2 * X * H) ^ m * ∏ l ∈ C, a l)) := by
      gcongr
      exact prod_nonneg fun l _ => ha l
    _ = _ := by push_cast; rw [mul_pow, mul_pow]; ring

private theorem activity_site {r M m : ℕ} {Q X ε s₁ : ℝ} {a : Λ → ℝ}
    (hQ : 0 ≤ Q) (hX : 1 ≤ X) (ha : ∀ l, 0 ≤ a l)
    (hload : ∀ P : Finset G, 1 ≤ T.load M P)
    {C₁ : ℝ} (h₁ : ∀ (y : G) (Y : Finset (Finset Λ)),
      (∀ C ∈ Y, connected S.supp C ∧ y ∈ supportUnion S.supp C) →
      ∑ C ∈ Y, Real.exp (s₁ * T.load M (supportUnion S.supp C)) *
        (∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l ≤ C₁ * ε) :
    SiteLe T M s₁ (baseSupp S) (activity S T r M m Q X a)
      ((2 * (r + 1) * 2 ^ m * C₁) * Q * X ^ m * ε) := by
  intro y Y hY
  let K : ℝ := 2 * (r + 1) * 2 ^ m * Q * X ^ m
  let Y' := Y.filter S.IsBase
  have hsum := h₁ y Y' fun C hC => by
    have hb := (mem_filter.mp hC).2
    exact ⟨hb.1, by simpa [baseSupp, hb, Selections.support] using hY C (mem_filter.mp hC).1⟩
  calc
    _ = ∑ C ∈ Y', Real.exp (s₁ * T.load M (S.support C)) *
        (2 * baseBound S T r M Q X m a C) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro C _
      by_cases hC : S.IsBase C <;> simp [baseSupp, activity, hC]
    _ ≤ ∑ C ∈ Y', K * (Real.exp (s₁ * T.load M (S.support C)) *
        (∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l) := by
      apply sum_le_sum
      intro C hC
      have hb := baseBound_le (r := r) (m := m) hQ hX ha hload (mem_filter.mp hC).2
      calc
        _ ≤ Real.exp (s₁ * T.load M (S.support C)) *
          (K * (∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
        _ = _ := by ring
    _ = K * (∑ C ∈ Y', Real.exp (s₁ * T.load M (supportUnion S.supp C)) *
        (∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l) := by rw [mul_sum]; rfl
    _ ≤ K * (C₁ * ε) := mul_le_mul_of_nonneg_left hsum
      (by dsimp [K]; positivity)
    _ = _ := by dsimp [K]; ring

/-- A fixed extra exponent absorbs the common rotation scale for any derivative order. -/
noncomputable def scaleCost (r : ℕ) (D : ℝ) : ℝ :=
  (r + 1) * ((r + 1) ^ r * (1 + D) ^ (8 * r) * (8 * r).factorial * r.factorial)

private theorem scale_cost_ge_one (r : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    1 ≤ scaleCost r D := by
  unfold scaleCost
  have h1 : 1 ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have h2 : (1 : ℝ) ≤ (8 * r).factorial := by exact_mod_cast Nat.factorial_pos _
  have h3 : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos _
  have h4 : 1 ≤ (1 + D) ^ (8 * r) := one_le_pow₀ (by linarith)
  exact one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h4) h2) h3)

private theorem scale_cost_bound {D X : ℝ} (hD : 0 ≤ D) (hX : 1 ≤ X)
    (r M : ℕ) (hM : (M : ℝ) ≤ X) (P : Finset G) (hload : 1 ≤ T.load M P) :
    (r + 1 : ℝ) * (scale T r M D P ^ r * r.factorial) ≤
      scaleCost r D * X ^ (8 * r) * Real.exp (T.load M P) := by
  let H : ℝ := T.load M P
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast hload
  have hh : 1 + D * M * H ≤ (1 + D) * X * H := by
    have h₁ : 1 ≤ X * H := one_le_mul_of_one_le_of_one_le hX hH
    have h₂ : D * M * H ≤ D * X * H := by gcongr
    linarith
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + D * M * H by positivity) hh (8 * r)
  have hfac : (0 : ℝ) < (8 * r).factorial := by positivity
  have he := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp H (by linarith) (8 * r))
  have hpow' : (1 + D * M * H) ^ (8 * r) ≤
      (1 + D) ^ (8 * r) * X ^ (8 * r) * (Real.exp H * (8 * r).factorial) := by
    refine hpow.trans ?_
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  unfold scale scaleCost
  rw [mul_pow, ← pow_mul]
  change (r + 1 : ℝ) * (((r + 1 : ℝ) ^ r * (1 + D * M * H) ^ (8 * r)) *
    r.factorial) ≤ _
  calc
    _ ≤ (r + 1 : ℝ) * (((r + 1 : ℝ) ^ r *
        ((1 + D) ^ (8 * r) * X ^ (8 * r) * (Real.exp H * (8 * r).factorial))) *
        r.factorial) := by gcongr
    _ = _ := by dsimp [H]; ring

private theorem baseSupp_tuple_eq (c : Tuple (Finset Λ)) (hc : ∀ i, S.IsBase (c.2 i)) :
    tupleGraph (baseSupp S) c = tupleGraph S.support c ∧
      tupleSupport (baseSupp S) c = S.tupleSupp c := by
  have he : baseSupp S ∘ c.2 = S.support ∘ c.2 := by
    funext i
    simp [baseSupp, hc i]
  exact ⟨congrArg overlapGraph he, by
    change univ.biUnion (baseSupp S ∘ c.2) = univ.biUnion (S.support ∘ c.2)
    exact congrArg (fun f => univ.biUnion f) he⟩

private theorem tuple_entry_bound {s D Q X : ℝ} {r M m : ℕ} {a : Λ → ℝ}
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hX : 1 ≤ X) (hM : (M : ℝ) ≤ X)
    (ha : ∀ l, 0 ≤ a l) (hload : ∀ P : Finset G, 1 ≤ T.load M P)
    (o : G) (c : Tuple (Finset Λ)) (hc : TupleGood S o c) :
    Real.exp (s * T.load M (S.tupleSupp c)) * 2 ^ (c.1 + 1) *
        envelope S T r M m D Q X a o c ≤
      (scaleCost r D * X ^ (8 * r)) *
        (Real.exp ((s + 1) * T.load M (tupleSupport (baseSupp S) c)) *
          (∑ i, (T.load M (baseSupp S (c.2 i)) : ℝ)) ^ 0 * factorialWeight c *
          |(ursell (tupleGraph (baseSupp S) c) : ℝ)| *
            ∏ i, activity S T r M m Q X a (c.2 i)) := by
  have he := baseSupp_tuple_eq c hc.1
  rw [he.1, he.2, pow_zero, mul_one]
  have hb : ∏ i, activity S T r M m Q X a (c.2 i) =
      2 ^ (c.1 + 1) * ∏ i, baseBound S T r M Q X m a (c.2 i) := by
    simp only [activity, hc.1, ite_true]
    rw [prod_mul_distrib]
    simp
  rw [hb, envelope, ite_eq_left hc]
  let H := T.load M (S.tupleSupp c)
  let K := (r + 1 : ℝ) * (scale T r M D (S.tupleSupp c) ^ r * r.factorial)
  let W := 2 ^ (c.1 + 1) * (coeff S c * ∏ i, baseBound S T r M Q X m a (c.2 i))
  have hW : 0 ≤ W := by
    dsimp [W]
    exact mul_nonneg (by positivity) (mul_nonneg (coeff_nonneg c)
      (prod_nonneg fun i _ => baseBound_nonneg r M m a hQ (by linarith) ha (c.2 i)))
  have hK := scale_cost_bound hD hX r M hM (S.tupleSupp c) (hload _)
  calc
    _ = (Real.exp (s * H) * W) * K := by dsimp [H, W, K]; ring
    _ ≤ (Real.exp (s * H) * W) * (scaleCost r D * X ^ (8 * r) * Real.exp H) :=
      mul_le_mul_of_nonneg_left hK (mul_nonneg (Real.exp_pos _).le hW)
    _ = _ := by
      dsimp [H, W, coeff]
      rw [add_mul, one_mul, Real.exp_add]
      ring

private theorem envelope_site {s D Q X ε C₂ : ℝ} {r M m : ℕ} {a : Λ → ℝ}
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hX : 1 ≤ X) (hM : (M : ℝ) ≤ X)
    (ha : ∀ l, 0 ≤ a l) (hload : ∀ P : Finset G, 1 ≤ T.load M P)
    (h₂ : ∀ (o : G) (Y : Finset (Tuple (Finset Λ))),
        (∀ c ∈ Y, (tupleGraph (baseSupp S) c).Connected ∧
          o ∈ tupleSupport (baseSupp S) c) →
          ∑ c ∈ Y, Real.exp ((s + 1) * T.load M (tupleSupport (baseSupp S) c)) *
            (∑ i, (T.load M (baseSupp S (c.2 i)) : ℝ)) ^ 0 * factorialWeight c *
              |(ursell (tupleGraph (baseSupp S) c) : ℝ)| *
                ∏ i, activity S T r M m Q X a (c.2 i) ≤ C₂ * ε)
    (o : G) (Y : Finset (Tuple (Finset Λ))) :
    ∑ c ∈ Y, Real.exp (s * T.load M (S.tupleSupp c)) * 2 ^ (c.1 + 1) *
        envelope S T r M m D Q X a o c ≤
      scaleCost r D * X ^ (8 * r) * (C₂ * ε) := by
  let Y' := Y.filter (TupleGood S o)
  have hY' : ∀ c ∈ Y', (tupleGraph (baseSupp S) c).Connected ∧
      o ∈ tupleSupport (baseSupp S) c := by
    intro c hc
    have hg := (mem_filter.mp hc).2
    rw [(baseSupp_tuple_eq c hg.1).1, (baseSupp_tuple_eq c hg.1).2]
    exact hg.2
  have hsum := h₂ o Y' hY'
  let K := scaleCost r D * X ^ (8 * r)
  let F := fun c : Tuple (Finset Λ) =>
    Real.exp ((s + 1) * T.load M (tupleSupport (baseSupp S) c)) *
      (∑ i, (T.load M (baseSupp S (c.2 i)) : ℝ)) ^ 0 * factorialWeight c *
        |(ursell (tupleGraph (baseSupp S) c) : ℝ)| *
          ∏ i, activity S T r M m Q X a (c.2 i)
  calc
    _ = ∑ c ∈ Y', Real.exp (s * T.load M (S.tupleSupp c)) * 2 ^ (c.1 + 1) *
        envelope S T r M m D Q X a o c := by
      rw [sum_filter]
      apply sum_congr rfl
      intro c _
      by_cases hc : TupleGood S o c <;> simp [envelope, hc]
    _ ≤ ∑ c ∈ Y', K * F c := sum_le_sum fun c hc =>
      tuple_entry_bound hD hQ hX hM ha hload o c (mem_filter.mp hc).2
    _ = K * ∑ c ∈ Y', F c := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum
      (mul_nonneg ((scale_cost_ge_one r hD).trans' zero_le_one) (by positivity))

/-- The two joining bounds, with a spare unit of exponent for the rotation scaling. -/
theorem envelope_sum (s : ℝ) (hs : 0 ≤ s) :
    ∃ s₁ : ℝ, s ≤ s₁ ∧ ∀ r m : ℕ, ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G Λ : Type) [AddCommGroup G]
        (S : Selections 𝕜 n G Λ) (T : Periods G) (u : ℝ) (M : ℕ)
        (Q X ε : ℝ) (a : Λ → ℝ),
        S.IsLocal T u → 0 < u → 1 ≤ M → (M : ℝ) ≤ X → 1 ≤ Q →
        S.HasBounds T u r M Q X m a → SiteLe T M s₁ S.supp a ε → 0 ≤ ε →
        C * Q * X ^ N * ε ≤ 1 →
        ∃ W : G → Tuple (Finset Λ) → ℝ,
          (∀ o c, 0 ≤ W o c) ∧
          (∀ sel o P E c, T.JetLe r u o E (S.smoothSummand T sel o P E c) (W o c)) ∧
          ∀ o (Y : Finset (Tuple (Finset Λ))),
            ∑ c ∈ Y, Real.exp (s * T.load M (S.tupleSupp c)) * 2 ^ (c.1 + 1) *
              W o c ≤ C * Q * X ^ N * ε := by
  obtain ⟨D, hD, hload⟩ := LoadSize.proof
  obtain ⟨s₂, hs₂, h₂⟩ := JoinTuples.proof (s + 1) (by linarith)
  obtain ⟨s₁, hs₁, h₁⟩ := JoinSets.proof s₂ (by linarith)
  refine ⟨s₁, by linarith, fun r m => ?_⟩
  obtain ⟨C₁, hC₁, hset⟩ := h₁ m
  obtain ⟨C₂, hC₂, htuple⟩ := h₂ 0
  let J : ℝ := 2 * (r + 1) * 2 ^ m * C₁
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hcost := scale_cost_ge_one r hD.le
  let C : ℝ := C₁ + C₂ * J + scaleCost r D * C₂ * J
  have hCJ : 0 ≤ C₂ * J := by positivity
  have hCJ' : 0 ≤ scaleCost r D * C₂ * J := by positivity
  have hC₁C : C₁ ≤ C := by dsimp [C]; linarith
  have hC₂C : C₂ * J ≤ C := by dsimp [C]; linarith
  have hC₃C : scaleCost r D * C₂ * J ≤ C := by dsimp [C]; linarith
  have hC : 1 ≤ C := hC₁.trans hC₁C
  let k := m + 8 * r + 2
  refine ⟨C, k, hC₁.trans hC₁C, ?_⟩
  intro 𝕜 _ n G Λ _ S T u M Q X ε a hS hu hM hMX hQ hB hSite hε hsmall
  have hX : 1 ≤ X := (by exact_mod_cast hM : (1 : ℝ) ≤ M).trans hMX
  have hH P := (hload G T M P hM).1
  have hsmall₁ : C₁ * (M : ℝ) ^ 2 * ε ≤ 1 := by
    calc
      _ ≤ (C * Q) * X ^ 2 * ε := by
        have hCQ : C₁ ≤ C * Q := hC₁C.trans (le_mul_of_one_le_right
          (zero_le_one.trans (hC₁.trans hC₁C)) hQ)
        gcongr
      _ ≤ C * Q * X ^ k * ε := by
        gcongr
        dsimp [k]
        omega
      _ ≤ _ := hsmall
  have hset' := hset G Λ T M S.supp a ε hM hS.supp_nonempty hB.nonneg hSite hsmall₁
  have hsite₂ := activity_site (r := r) (m := m) (by linarith : 0 ≤ Q) hX hB.nonneg hH hset'
  let ε₂ := J * Q * X ^ m * ε
  have hsmall₂ : C₂ * (M : ℝ) ^ 2 * ε₂ ≤ 1 := by
    calc
      _ ≤ C₂ * X ^ 2 * ε₂ := by
        have : 0 ≤ ε₂ := by dsimp [ε₂]; positivity
        gcongr
      _ = (C₂ * J) * Q * X ^ (m + 2) * ε := by dsimp [ε₂]; rw [pow_add]; ring
      _ ≤ C * Q * X ^ k * ε := by
        gcongr
        dsimp [k]
        omega
      _ ≤ _ := hsmall
  have htuple' := htuple G (Finset Λ) T M (baseSupp S) (activity S T r M m Q X a) ε₂
    hM (baseSupp_nonempty hS) (activity_nonneg (by linarith) (by linarith) hB.nonneg)
    hsite₂ hsmall₂
  let W := envelope S T r M m D Q X a
  refine ⟨W, envelope_nonneg hD.le (by linarith) (by linarith) hB.nonneg,
    envelope_jet hS hB hD.le (by linarith) (by linarith) hu
      (fun P => (hload G T M P hM).2.2.2.2), ?_⟩
  intro o Y
  calc
    _ ≤ scaleCost r D * X ^ (8 * r) * (C₂ * ε₂) :=
      envelope_site hD.le (by linarith) hX hMX hB.nonneg hH htuple' o Y
    _ = (scaleCost r D * C₂ * J) * Q * X ^ (m + 8 * r) * ε := by
      dsimp [ε₂]
      rw [pow_add]
      ring
    _ ≤ C * Q * X ^ k * ε := by
      gcongr
      dsimp [k]
      omega

end SigmaModel.ExpLogTuples
