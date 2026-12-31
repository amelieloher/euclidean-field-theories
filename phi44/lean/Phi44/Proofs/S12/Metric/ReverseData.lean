module

public import Phi44.Proofs.S12.Metric.Markov
import all Phi44.Proofs.S12.Metric.Markov

/-!
# The level indices of the reversed chain

The top energy in the reversed chain is the energy of the level
where the curvature is read in (e.metric).
-/

open Matrix

namespace Phi44.Proofs

/-- Identify the top energy in the definition used by e.transport. -/
public theorem metric_reverse_energy_top (C : ObservationChain) (e n : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1) :
    transferReverseEnergy C e n he hn 0 =
      transportEnergy (congrArg C.extSide (show (e + n - 1) + 1 = e + n by omega))
        (C.H (e + n - 1)) := by
  rfl

/-- The forward level at depth `d` has the side of the reversed chain. -/
public theorem metric_reverse_side (C : ObservationChain) (e n d j : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1) (hd : d ≤ n) (hj : e + (n - d) = j + 1) :
    C.side j = chainSide C.b (C.extSide (e + n)) d := by
  have hh := transferChainSide C e n he hn d hd
  rw [hj] at hh
  exact hh

/-- At each step the reversed fine energy is the native step energy
transported along the equality of the coarse sides. -/
public theorem metric_reverse_energy_step (C : ObservationChain) (e n d j : ℕ)
    (he : 0 < e) (hn : e + n ≤ C.M + 1) (hd : d < n)
    (hj : e + (n - (d + 1)) = j + 1)
    (hs : C.side (j + 1) = chainSide C.b (C.extSide (e + n)) d) :
    transferReverseEnergy C e n he hn (d + 1) =
      transportEnergy (congrArg (C.b * ·) hs) (C.stepEnergy j (by omega)) := by
  rw [transferReverseEnergy, dite_eq_left hd]
  have hh (r : ℕ) (p : 0 < r) (q : r ≤ C.M)
      (h : r = j + 1) (s : C.extSide (r + 1) = chainSide C.b (C.extSide (e + n)) d) :
      transportEnergy (congrArg (C.b * ·) s) (transferNativeStepEnergy C r p q) =
        transportEnergy (congrArg (C.b * ·) hs) (C.stepEnergy j (by omega)) := by
    subst r
    rfl
  exact hh _ _ _ hj (transferChainSide_next C e n he hn d hd)

/-- A link on the native types of the step from `j` to `j + 1`. -/
@[expose] public def metric_native_link (C : ObservationChain) (J : C.LinkFamily)
    (j : ℕ) (hj : j < C.M) (s : TorusField (C.side (j + 1)))
    (φ : TorusField (C.b * C.side (j + 1))) :
    Matrix (TorusSite (C.b * C.side (j + 1))) (TorusSite (C.side (j + 1))) ℝ :=
  Matrix.of fun x y => J (j + 1) s (castField (C.side_step j hj).symm φ)
    (castSite (C.side_step j hj).symm x) y

/-- The native link is the link appearing in Lemma 12.1. -/
public theorem metric_native_link_spec (C : ObservationChain) (J : C.LinkFamily)
    (hJ : C.IsLinkFamily J) (j : ℕ) (hj : j < C.M) :
    IsLink C.b (C.stepEnergy j hj) (metric_native_link C J j hj) :=
  hJ.2 j (Nat.succ_le_of_lt hj)

/-- The entries of the reverse link read in their native one-step types. -/
public theorem metric_reverse_link_step (C : ObservationChain) (J : C.LinkFamily)
    (e n d j : ℕ) (he : 0 < e) (hn : e + n ≤ C.M + 1) (hd : d < n)
    (hj : e + (n - (d + 1)) = j + 1)
    (hs : C.side (j + 1) = chainSide C.b (C.extSide (e + n)) d)
    (s : TorusField (C.side (j + 1))) (φ : TorusField (C.b * C.side (j + 1)))
    (x : TorusSite (C.b * C.side (j + 1))) (y : TorusSite (C.side (j + 1))) :
    transferReverseLink C J e n he hn d (castField hs s) (castField (congrArg (C.b * ·) hs) φ)
      (castSite (congrArg (C.b * ·) hs) x) (castSite hs y) =
      metric_native_link C J j (by omega) s φ x y := by
  rw [transferReverseLink, dite_eq_left hd]
  have hh {a a' N' : ℕ} (h₁ : a = C.b * a') (h₂ : a' = N') (h₃ : a = C.b * N')
      (L : TorusField a' → TorusField a → Matrix (TorusSite a) (TorusSite a') ℝ)
      (s₀ : TorusField a') (φ₀ : TorusField (C.b * a'))
      (x₀ : TorusSite (C.b * a')) (y₀ : TorusSite a') :
      transferCastLink h₃ h₂ L (castField h₂ s₀) (castField (congrArg (C.b * ·) h₂) φ₀)
        (castSite (congrArg (C.b * ·) h₂) x₀) (castSite h₂ y₀) =
        L s₀ (castField h₁.symm φ₀) (castSite h₁.symm x₀) y₀ := by
    subst N'
    subst a
    rfl
  have hk (r : ℕ) (h : r = j + 1)
      (h₂ : C.extSide (r + 1) = chainSide C.b (C.extSide (e + n)) d)
      (h₃ : C.extSide r = C.b * chainSide C.b (C.extSide (e + n)) d) :
      transferCastLink h₃ h₂ (J r) (castField hs s) (castField (congrArg (C.b * ·) hs) φ)
        (castSite (congrArg (C.b * ·) hs) x) (castSite hs y) =
        metric_native_link C J j (by omega) s φ x y := by
    subst r
    exact hh (C.side_step j (by omega)) hs h₃ (J (j + 1)) s φ x y
  exact hk _ hj (transferChainSide_next C e n he hn d hd)
    (transferChainSide C e n he hn (d + 1) (by omega))

end Phi44.Proofs
