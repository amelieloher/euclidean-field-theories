module

public import YMFlow.M2.Proofs.FixedField.S1.CV2
public import YMFlow.M2.Proofs.FixedField.S1.Hyp

/-!
# l.fixedfield, Step 1: the exponent of one torus as data `F0, F1, χ, R`

For a coarse field `B` on the torus of side `L_c`, `V_σ = exp(σB)`, `U₀(σ) = U_*(V_σ)` and, in the
coordinates `a ↦ exp(a)U₀(σ)` of the free links,
`F0(σ,a) = Φ(U(a),V_σ) - Φ(U₀,V_σ)`, `F1(σ,a) = W_1(U(a)) - W_1(U₀) - Σ_f log(J(a_f)/J(0))`,
`χ_s(σ,a) = Σ_{h≥2} s^{2h-4}(W_h(U(a)) - W_h(U₀))`; then `Ysf F0 F1 χ σ s = Yexp` and `Sf R σ s = Sset`.
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.SUChart (coordE coordE_apply)

namespace YMFlow.M2.Proofs.FixedField.S1

open MeasureTheory Set Metric

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The coordinates of the free links. -/
abbrev FE (K : Construction N ε) (Lc : ℕ+) : Type :=
  EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)

/-- The Lie algebra valued fine fields. -/
abbrev Fld (K : Construction N ε) (Lc : ℕ+) : Type := Field (Torus (K.fineSide Lc)) (Lie N)

/-- The free coordinates as a field which vanishes on the tree. -/
def iotaF (K : Construction N ε) (Lc : ℕ+) : FE K Lc →L[ℝ] Fld K Lc :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a e => if h : inTreeT K.b e then 0 else ∑ α, a (⟨e, h⟩, α) • lieBasis N α
      map_add' := fun a a' => by
        funext e
        by_cases h : inTreeT K.b e
        · simp [h]
        · simp [h, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        funext e
        by_cases h : inTreeT K.b e
        · simp [h]
        · simp [h, Finset.smul_sum, smul_smul] }

theorem iotaF_free (K : Construction N ε) (Lc : ℕ+) (a : FE K Lc) (f : FreeT K.b (K.fineSide Lc)) :
    iotaF K Lc a f.1 = coordE _ N a f := by
  rw [coordE_apply]
  show (if h : inTreeT K.b f.1 then 0 else _) = _
  rw [dif_neg f.2]

theorem iotaF_tree (K : Construction N ε) (Lc : ℕ+) (a : FE K Lc) {e : Link (Torus (K.fineSide Lc))}
    (he : inTreeT K.b e) : iotaF K Lc a e = 0 := by
  show (if h : inTreeT K.b e then 0 else _) = _
  rw [dif_pos he]

variable (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
  (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (B : Field (Torus Lc) (Lie N))
  (H : HaarChart N)

/-- `V_σ = exp(σB)`. -/
def Vs (B : Field (Torus Lc) (Lie N)) (σ : ℝ) : Field (Torus Lc) (SU N) := expField (σ • B)

/-- `U₀(σ) = U_*(V_σ)`. -/
def U0 (σ : ℝ) : Field (Torus (K.fineSide Lc)) (SU N) := Ustar (Vs B σ)

/-- `log U₀(σ)`, link by link. -/
def Lfull (σ : ℝ) : Fld K Lc := fun e => logSU (U0 K Ustar B σ e)

/-- `F0(σ,a) = Φ(exp(a)U₀, V_σ) - Φ(U₀, V_σ)`. -/
def F0 (p : ℝ × FE K Lc) : ℝ :=
  torusPhi K (W 0) (Uz K Lc (U0 K Ustar B p.1) p.2) (Vs B p.1) -
    torusPhi K (W 0) (U0 K Ustar B p.1) (Vs B p.1)

/-- `W_h(exp(a)U₀) - W_h(U₀)`. -/
def Wd (h : Fin (q + 1)) (p : ℝ × FE K Lc) : ℝ :=
  (W h).onTorus (Uz K Lc (U0 K Ustar B p.1) p.2) - (W h).onTorus (U0 K Ustar B p.1)

/-- `F1(σ,a) = W_1(exp(a)U₀) - W_1(U₀) - Σ_f log(J(a_f)/J(0))`. -/
def F1 (p : ℝ × FE K Lc) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => (h : ℕ) = 1), Wd K W Ustar B h p -
    ∑ f, Real.log (H.J (coordE _ N p.2 f) / H.J 0)

/-- `χ_s(σ,a) = Σ_{h≥2} s^{2h-4}(W_h(exp(a)U₀) - W_h(U₀))`. -/
def chi (s : ℝ) (p : ℝ × FE K Lc) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 2 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 4) * Wd K W Ustar B h p

/-- The region in the coordinates `a`. -/
def Rg (ρc r σ : ℝ) : Set (FE K Lc) :=
  {a | ∀ f, ‖coordE _ N a f‖ ≤ ρc ∧ absSU (expSU (coordE _ N a f) * U0 K Ustar B σ f.1) ≤ r}

theorem Sf_Rg (ρc r σ s : ℝ) : Sf (Rg K Ustar B ρc r) σ s = Sset K Lc (U0 K Ustar B σ) ρc r s := rfl

theorem sum_split (s : ℝ) (w : Fin (q + 1) → ℝ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 1 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 2) * w h =
      ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => (h : ℕ) = 1), w h +
        s ^ 2 * ∑ h ∈ Finset.univ.filter (fun h : Fin (q + 1) => 2 ≤ (h : ℕ)), s ^ (2 * (h : ℕ) - 4) * w h := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rcases Nat.lt_or_ge (h : ℕ) 2 with h2 | h2
  · interval_cases hh : (h : ℕ) <;> simp
  · rw [if_pos (by omega), if_neg (by omega), if_pos h2, ← mul_assoc, ← pow_add]
    simp only [zero_add]
    congr 2
    omega

theorem Ysf_eq (σ s : ℝ) (z : FE K Lc) :
    Ysf (F0 K W Ustar B) (F1 K W Ustar B H) (chi K W Ustar B) σ s z =
      Yexp K W Lc H (Vs B σ) (U0 K Ustar B σ) s z := by
  rw [Ysf, Yexp, F0, F1, chi]
  simp only [Wd]
  rw [sum_split]
  ring

end YMFlow.M2.Proofs.FixedField.S1
