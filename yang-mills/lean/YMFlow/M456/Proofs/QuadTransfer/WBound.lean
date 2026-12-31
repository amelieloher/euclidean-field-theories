module

public import YMFlow.M456.Proofs.QuadTransfer.WordSum
public import YMFlow.Lib.Haar.Haar05

/-!
# l.quadtransfer: bounds of a word sum and of its first two frame derivatives

For a word sum `ws` whose words have at most `n` link letters, all in the set `S`, and mass `M`:
`|f| ≤ K₀M`, `Σ_a |∂_a f| ≤ K₀(c_U n)M`, `Σ_{a,b} |∂_b∂_a f| ≤ K₀(c_U n)²M` (uniform in the number of links),
and `∂_a f = 0`, `∂_b ∂_a f = 0` when `a.1 ∉ S` (`b.1 ∉ S`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem vD_wsf (ws : List (ℝ × List (Letter ι N))) (a : HS.VecIdx ι N) :
    vD (wsf ws) a = wsf (dWS a ws) :=
  funext fun U => vDeriv_wsf a U ws

theorem sum_abs_vD_wsf_le {n : ℕ} {ws : List (ℝ × List (Letter ι N))} (h : NlkLe n ws)
    (U : ι → SU N) : ∑ a, |vD (wsf ws) a U| ≤ cK0 N * (cU N * n) * mass ws := by
  calc ∑ a, |vD (wsf ws) a U| = ∑ a, |wsf (dWS a ws) U| := by simp_rw [vD_wsf]
    _ ≤ ∑ a, cK0 N * mass (dWS a ws) := Finset.sum_le_sum fun a _ => abs_wsf_le _ _
    _ = cK0 N * ∑ a, mass (dWS a ws) := by rw [Finset.mul_sum]
    _ ≤ cK0 N * (cU N * n * mass ws) := mul_le_mul_of_nonneg_left (sum_mass_dWS h) (cK0_nonneg N)
    _ = cK0 N * (cU N * n) * mass ws := by ring

theorem sum_abs_vD_vD_wsf_le {n : ℕ} {ws : List (ℝ × List (Letter ι N))} (h : NlkLe n ws)
    (U : ι → SU N) : ∑ a, ∑ b, |vD (vD (wsf ws) a) b U| ≤ cK0 N * (cU N * n) ^ 2 * mass ws := by
  have h1 : ∀ a, ∑ b, |vD (vD (wsf ws) a) b U| ≤ cK0 N * (cU N * n) * mass (dWS a ws) := by
    intro a
    rw [vD_wsf]
    exact sum_abs_vD_wsf_le (nlkLe_dWS h a) U
  calc ∑ a, ∑ b, |vD (vD (wsf ws) a) b U| ≤ ∑ a, cK0 N * (cU N * n) * mass (dWS a ws) :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = cK0 N * (cU N * n) * ∑ a, mass (dWS a ws) := by rw [Finset.mul_sum]
    _ ≤ cK0 N * (cU N * n) * (cU N * n * mass ws) :=
        mul_le_mul_of_nonneg_left (sum_mass_dWS h)
          (mul_nonneg (cK0_nonneg N) (mul_nonneg (cU_nonneg N) (Nat.cast_nonneg n)))
    _ = cK0 N * (cU N * n) ^ 2 * mass ws := by ring

omit [Fintype ι] in
theorem vD_wsf_eq_zero {S : Set ι} {ws : List (ℝ × List (Letter ι N))} (h : WSIn S ws)
    {a : HS.VecIdx ι N} (ha : a.1 ∉ S) (U : ι → SU N) : vD (wsf ws) a U = 0 := by
  rw [vD_wsf, dWS_eq_nil h ha]
  rfl

/-- `c · ws`, the word sum of `c · wsf ws`. -/
def smulWS (c : ℝ) (ws : List (ℝ × List (Letter ι N))) : List (ℝ × List (Letter ι N)) :=
  ws.map fun p => (c * p.1, p.2)

omit [Fintype ι] [DecidableEq ι] in
theorem wsf_smulWS (c : ℝ) (ws : List (ℝ × List (Letter ι N))) (U : ι → SU N) :
    wsf (smulWS c ws) U = c * wsf ws U := by
  induction ws with
  | nil => simp [smulWS, wsf]
  | cons p ws ih =>
    simp only [smulWS, List.map_cons, wsf_cons] at ih ⊢
    rw [ih]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem mass_smulWS (c : ℝ) (ws : List (ℝ × List (Letter ι N))) : mass (smulWS c ws) = |c| * mass ws := by
  induction ws with
  | nil => simp [smulWS, mass]
  | cons p ws ih =>
    simp only [smulWS, List.map_cons, mass, List.sum_cons, abs_mul] at ih ⊢
    rw [ih]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem nlkLe_smulWS {n : ℕ} (c : ℝ) {ws : List (ℝ × List (Letter ι N))} (h : NlkLe n ws) :
    NlkLe n (smulWS c ws) := by
  intro p hp
  simp only [smulWS, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h q hq

omit [Fintype ι] [DecidableEq ι] in
theorem wsIn_smulWS {S : Set ι} (c : ℝ) {ws : List (ℝ × List (Letter ι N))} (h : WSIn S ws) :
    WSIn S (smulWS c ws) := by
  intro p hp
  simp only [smulWS, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h q hq

/-- The concatenation of a family of word sums. -/
def bigWS {β : Type} (l : List β) (f : β → List (ℝ × List (Letter ι N))) : List (ℝ × List (Letter ι N)) :=
  l.flatMap f

omit [Fintype ι] [DecidableEq ι] in
theorem wsf_bigWS {β : Type} (l : List β) (f : β → List (ℝ × List (Letter ι N))) (U : ι → SU N) :
    wsf (bigWS l f) U = (l.map fun b => wsf (f b) U).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [bigWS, List.flatMap_cons, wsf_append, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]

omit [Fintype ι] [DecidableEq ι] in
theorem mass_bigWS {β : Type} (l : List β) (f : β → List (ℝ × List (Letter ι N))) :
    mass (bigWS l f) = (l.map fun b => mass (f b)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [bigWS, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    simp [mass, List.sum_append]

omit [Fintype ι] [DecidableEq ι] in
theorem nlkLe_bigWS {n : ℕ} {β : Type} (l : List β) {f : β → List (ℝ × List (Letter ι N))}
    (h : ∀ b ∈ l, NlkLe n (f b)) : NlkLe n (bigWS l f) := by
  intro p hp
  simp only [bigWS, List.mem_flatMap] at hp
  obtain ⟨b, hb, hp⟩ := hp
  exact h b hb p hp

omit [Fintype ι] [DecidableEq ι] in
theorem wsIn_bigWS {S : Set ι} {β : Type} (l : List β) {f : β → List (ℝ × List (Letter ι N))}
    (h : ∀ b ∈ l, WSIn S (f b)) : WSIn S (bigWS l f) := by
  intro p hp
  simp only [bigWS, List.mem_flatMap] at hp
  obtain ⟨b, hb, hp⟩ := hp
  exact h b hb p hp

end YMFlow.M456.Proofs.QuadTransfer
