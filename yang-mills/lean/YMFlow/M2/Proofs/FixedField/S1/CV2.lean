module

public import YMFlow.M2.Proofs.FixedField.S1.CV
public import YMFlow.Lib.Series.Series06

/-!
# l.fixedfield, Step 1: `laplaceIntV` at `β = s^{-2}` in the scaled coordinates around `U₀`

`laplaceIntV = s^D J(0)^n exp(-s^{-2} Φ(U₀,V) - Σ_{h≥1} s^{2h-2} W_h(U₀)) ∫_{S_s} exp(-Y_s)`, with
`Y_s(z) = s^{-2}(Φ(U(sz),V) - Φ(U₀,V)) + Σ_{h≥1} s^{2h-2}(W_h(U(sz)) - W_h(U₀)) - Σ_f log(J(sz_f)/J(0))` and
`U(a) = exp(a)U₀` on the free links.
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.Resolvent (treeExt)
open YMFlow.Lib.SUChart (coordE integral_pi_haar)
open YMFlow.Lib.Series (sum_fin_succ_rpow)

namespace YMFlow.M2.Proofs.FixedField.S1

open MeasureTheory Set Metric

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `U(a) = exp(a)U₀` on the free links, one on the tree. -/
def Uz (K : Construction N ε) (Lc : ℕ+) (U₀ : Field (Torus (K.fineSide Lc)) (SU N))
    (a : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) : Field (Torus (K.fineSide Lc)) (SU N) :=
  treeExt K.b (K.fineSide Lc) fun f => expSU (coordE _ N a f) * U₀ f.1

/-- The region of the scaled coordinates. -/
def Sset (K : Construction N ε) (Lc : ℕ+) (U₀ : Field (Torus (K.fineSide Lc)) (SU N)) (ρc r s : ℝ) :
    Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) :=
  {z | ∀ f, ‖coordE _ N (s • z) f‖ ≤ ρc ∧ absSU (expSU (coordE _ N (s • z) f) * U₀ f.1) ≤ r}

/-- The exponent in the scaled coordinates. -/
def Yexp (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+) (H : HaarChart N)
    (V : Field (Torus Lc) (SU N)) (U₀ : Field (Torus (K.fineSide Lc)) (SU N)) (s : ℝ)
    (z : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) : ℝ :=
  (s ^ 2)⁻¹ * (torusPhi K (W 0) (Uz K Lc U₀ (s • z)) V - torusPhi K (W 0) U₀ V) +
    ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
      s ^ (2 * (h : ℕ) - 2) * ((W h).onTorus (Uz K Lc U₀ (s • z)) - (W h).onTorus U₀) -
    ∑ f, Real.log (H.J (coordE _ N (s • z) f) / H.J 0)

theorem rpow_inv_sq {s : ℝ} (hs : 0 < s) {h : ℕ} (hh : 1 ≤ h) :
    ((s ^ 2)⁻¹) ^ ((1 : ℝ) - (h : ℕ)) = s ^ (2 * h - 2) := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub,
    show ((h : ℝ) - 1) = ((h - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub hh]; ring, Real.rpow_natCast, ← pow_mul]
  congr 1
  omega

/-- The integrand at one point. -/
theorem integrand_eq (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+)
    (H : HaarChart N) {ρc r s : ℝ} (hρ : ρc < H.r) (hs : 0 < s) (V : Field (Torus Lc) (SU N))
    (U₀ : Field (Torus (K.fineSide Lc)) (SU N))
    (z : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) :
    (∏ f, (closedBall (0 : Lie N) ρc).indicator H.J (coordE _ N (s • z) f)) *
        lapG K W Lc r ((s ^ 2)⁻¹) V (fun f => expSU (coordE _ N (s • z) f) * U₀ f.1) =
      H.J 0 ^ Fintype.card (FreeT K.b (K.fineSide Lc)) *
        Real.exp (-((s ^ 2)⁻¹ * torusPhi K (W 0) U₀ V) -
          ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 2) * (W h).onTorus U₀) *
        (Sset K Lc U₀ ρc r s).indicator (fun z => Real.exp (-Yexp K W Lc H V U₀ s z)) z := by
  set a := coordE _ N (s • z)
  have hUz : Uz K Lc U₀ (s • z) = treeExt K.b (K.fineSide Lc) (fun f => expSU (a f) * U₀ f.1) := rfl
  by_cases hz : z ∈ Sset K Lc U₀ ρc r s
  · rw [indicator_of_mem hz]
    have hb : ∀ f, a f ∈ ball (0 : Lie N) H.r := fun f => by
      rw [mem_ball, dist_zero_right]; exact lt_of_le_of_lt (hz f).1 hρ
    have hJ0 : 0 < H.J 0 := H.J_pos 0 (mem_ball_self H.r_pos)
    have hJ : ∀ f, 0 < H.J (a f) := fun f => H.J_pos _ (hb f)
    have hprod : ∏ f, (closedBall (0 : Lie N) ρc).indicator H.J (a f) =
        H.J 0 ^ Fintype.card (FreeT K.b (K.fineSide Lc)) *
          Real.exp (∑ f, Real.log (H.J (a f) / H.J 0)) := by
      rw [← Finset.card_univ, ← Finset.prod_const, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun f _ => ?_
      rw [indicator_of_mem (show a f ∈ closedBall (0 : Lie N) ρc by
        rw [mem_closedBall, dist_zero_right]; exact (hz f).1), Real.exp_log (div_pos (hJ f) hJ0)]
      field_simp
    have hG : lapG K W Lc r ((s ^ 2)⁻¹) V (fun f => expSU (a f) * U₀ f.1) =
        Real.exp (-((s ^ 2)⁻¹ * torusPhi K (W 0) (Uz K Lc U₀ (s • z)) V) -
          ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
            s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (Uz K Lc U₀ (s • z))) := by
      rw [lapG, if_pos fun f => (hz f).2, hUz]
      congr 1
      rw [sum_fin_succ_rpow, torusPhi]
      have hw : ∀ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)),
          ((s ^ 2)⁻¹) ^ ((1 : ℝ) - (h : ℕ)) * (W h).onTorus (treeExt K.b (K.fineSide Lc) (fun f => expSU (a f) * U₀ f.1)) =
            s ^ (2 * (h : ℕ) - 2) * (W h).onTorus (treeExt K.b (K.fineSide Lc) (fun f => expSU (a f) * U₀ f.1)) :=
          fun h hh => by
        rw [rpow_inv_sq hs (Finset.mem_filter.1 hh).2]
      rw [Finset.sum_congr rfl hw]
      ring
    rw [hprod, hG, mul_assoc, ← Real.exp_add, mul_assoc (H.J 0 ^ _), ← Real.exp_add]
    congr 2
    rw [Yexp]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  · rw [indicator_of_notMem hz, mul_zero]
    simp only [Sset, mem_setOf_eq, not_forall] at hz
    obtain ⟨f, hf⟩ := hz
    by_cases h1 : ‖a f‖ ≤ ρc
    · have h2 : ¬ absSU (expSU (a f) * U₀ f.1) ≤ r := fun h2 => hf ⟨h1, h2⟩
      rw [lapG, if_neg (fun h => h2 (h f)), mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_univ f) (indicator_of_notMem (show a f ∉ closedBall (0 : Lie N) ρc by
        rw [mem_closedBall, dist_zero_right]; exact h1) _), zero_mul]

/-- **`laplaceIntV` in the scaled coordinates around `U₀`.** -/
theorem laplaceIntV_eq_scaled (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (H : HaarChart N) {ρc r s : ℝ} (hρ : ρc < H.r) (hs : 0 < s) (V : Field (Torus Lc) (SU N))
    (U₀ : Field (Torus (K.fineSide Lc)) (SU N))
    (hsupp : ∀ (f : FreeT K.b (K.fineSide Lc)) (x : SU N), absSU (x * U₀ f.1) ≤ r →
      x ∈ expSU '' closedBall (0 : Lie N) ρc)
    (hmeas : AEStronglyMeasurable (fun x => lapG K W Lc r ((s ^ 2)⁻¹) V (fun f => x f * U₀ f.1))
      (Measure.pi fun _ => haarSU N)) :
    laplaceIntV K W Lc r ((s ^ 2)⁻¹) V =
      s ^ Fintype.card (FreeT K.b (K.fineSide Lc) × LieIdx N) *
        (H.J 0 ^ Fintype.card (FreeT K.b (K.fineSide Lc)) *
          Real.exp (-((s ^ 2)⁻¹ * torusPhi K (W 0) U₀ V) -
            ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 2) * (W h).onTorus U₀) *
          ∫ z, (Sset K Lc U₀ ρc r s).indicator (fun z => Real.exp (-Yexp K W Lc H V U₀ s z)) z) := by
  rw [laplaceIntV_eq_free, integral_mulRight_pi (fun f => U₀ f.1)]
  have hsupp' : ∀ x, x ∉ univ.pi (fun _ : FreeT K.b (K.fineSide Lc) => expSU '' closedBall (0 : Lie N) ρc) →
      lapG K W Lc r ((s ^ 2)⁻¹) V (fun f => x f * U₀ f.1) = 0 := by
    intro x hx
    simp only [mem_pi, mem_univ, true_implies, not_forall] at hx
    obtain ⟨f, hf⟩ := hx
    rw [lapG, if_neg]
    exact fun h => hf (hsupp f _ (h f))
  rw [integral_pi_haar H hρ _ _ hmeas hsupp', integral_scale _ hs]
  congr 1
  simp only [integrand_eq K W Lc H hρ hs V U₀]
  rw [integral_const_mul]

end YMFlow.M2.Proofs.FixedField.S1
