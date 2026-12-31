module

public import Phi44.Defs.S1011.TwoTori
public import Phi44.Defs.S8a.Coords

/-! Transporting each native renormalization step to the two matched
levels (paper lines 3600 and 3660). -/

namespace Phi44.Proofs

public theorem qdiff_transport_window {b j N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (e : N = N') {H : TorusField N → ℝ} {a : AdmConstants} {t K W g ν r gm : ℝ}
    (h : InWindow b j N a t K W g 0 H ν r gm) :
    InWindow b j N' a t K W g 0 (transportEnergy e H) ν r gm := by
  subst N'
  have he : transportEnergy rfl H = H := by
    funext φ
    congr 1
  rwa [he]

private theorem qdiff_transport_trans {N N' N'' : ℕ} (e : N = N') (e' : N' = N'')
    (H : TorusField N → ℝ) :
    transportEnergy e' (transportEnergy e H) = transportEnergy (e.trans e') H := by
  subst N'
  subst N''
  rfl

private theorem qdiff_rg_transport {b N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (e : N = N') (H : TorusField (b * N) → ℝ) :
    transportEnergy e (rgStep b N H) =
      rgStep b N' (transportEnergy (congrArg (b * ·) e) H) := by
  subst N'
  rfl

private theorem qdiff_transport_index {L : ℕ → ℕ} (H : ∀ i, TorusField (L i) → ℝ)
    {i j N : ℕ} (h : i = j) (e : L i = N) (e' : L j = N) :
    transportEnergy e (H i) = transportEnergy e' (H j) := by
  subst j
  rfl

/-- At the next matched index the primed energy is the RG image
of the primed energy at the current index. -/
public theorem qdiff_prime_step {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    {M j : ℕ} (hj : 1 ≤ j) (hM : j + 1 ≤ M) :
    primeEnergy T M (j + 1) = rgStep D.b (D.levSide M (j + 1))
      (transportEnergy (levelSide_succ D.Q D.b M j hM) (primeEnergy T M j)) := by
  have hn : j - 1 + 1 ≤ M - 1 := by omega
  have hidx : j - 1 + 1 = j := by omega
  change primeEnergy T M (j + 1) = rgStep D.b (levelSide D.Q D.b M (j + 1))
    (transportEnergy (levelSide_succ D.Q D.b M j hM) (primeEnergy T M j))
  unfold primeEnergy
  rw [dite_eq_left (show 1 ≤ j + 1 by omega), dite_eq_left hj]
  have hflow := flowEnergy_succ D.b D.Q (M - 1) (T.lam (M - 1)) g (j - 1) hn
  rw [stepEnergy_eq _ _ _ _ _ _ hn] at hflow
  let e : levelSide D.Q D.b (M - 1) (j - 1 + 1) = D.levSide M (j + 1) :=
    (congrArg (levelSide D.Q D.b (M - 1)) hidx).trans
      (prime_side_eq D.Q D.b M (j + 1) (by omega))
  have h₁ :
      transportEnergy (prime_side_eq D.Q D.b M (j + 1) (by omega))
        (flowEnergy D.b D.Q (M - 1) (T.lam (M - 1)) g (j + 1 - 1)) =
      transportEnergy e (flowEnergy D.b D.Q (M - 1) (T.lam (M - 1)) g (j - 1 + 1)) := by
    apply qdiff_transport_index (flowEnergy D.b D.Q (M - 1) (T.lam (M - 1)) g)
    omega
  rw [h₁, hflow, qdiff_rg_transport]
  simp only [qdiff_transport_trans]
  rfl

end Phi44.Proofs
