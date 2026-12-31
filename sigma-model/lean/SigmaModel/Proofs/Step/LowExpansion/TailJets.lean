module

public import SigmaModel.Proofs.Step.LowExpansion.NumeratorJets
public import SigmaModel.Proofs.Step.LowExpansion.DisplacementTail

/-! Exponential displacement tails with all rotation derivatives (L2057–L2060). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical LiftFlatScore PolynomialSums LocNear

variable {E X X' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : FormalInput X X') (φ : E → Leg X X' → Amb n) (τ : E → ℝ)
  (x : E) (R : ℝ) (D : FormalInput.ParameterData (r := 16) I φ τ x R)

include D in
theorem old_family_tail_jet (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : X)
    (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) {σ B T : ℝ} (hσ : 0 ≤ σ)
    (hbox : FamilyLe σ B (I.poly p.1 p.2)) (hs : ∀ r ∈ S, T ≤ polyLength r) :
    LiftFlatScore.JetAt 16 (fun z => ∑ r ∈ S,
      I.poly p.1 p.2 r • FormalInput.pathPoly I (φ z) o r (τ z)) x
      (3 * Real.exp (-σ*T) * B * R^18000024) := by
  have hk : p.2 ≤ 3 := by
    simp only [polyOrders,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hj := LiftFlatScore.JetAt.sum S (fun r _ =>
    (FormalInput.poly_jet I φ τ x R D o hk r).smul (I.poly p.1 p.2 r))
  apply hj.mono
  have htail := ModelTaylorAux.family_tail_sum hσ (I.poly p.1 p.2) hbox (fun r => r ∈ S) hs
  simp only [Real.norm_eq_abs]
  have hmass : (∑ r ∈ S, |I.poly p.1 p.2 r| * (1+|compensation r|)) ≤
      3*Real.exp (-σ*T)*B := by
    have hh := htail.1.sum_le_tsum S (fun r _ => by split <;> positivity)
    apply le_trans _ (hh.trans htail.2)
    apply Finset.sum_le_sum
    intro r hr
    simp [hr]
  calc
    _ = (∑ r ∈ S, |I.poly p.1 p.2 r| *(1+|compensation r|)) * R^18000024 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (by positivity [D.composition.two])

/-- The time-scaled sum over arbitrary retained tails, with a bound by the common
weighted exterior coefficient norm. -/
noncomputable def oldTail (I : FormalInput X X') (ψ : Leg X X' → Amb n)
    (Y : X') (P : Finset (ℕ × ℕ))
    (S : ∀ p : ℕ × ℕ, X → Finset (Fin p.2 → Site 0 0 × Site 0 0)) (t : ℝ) : ℝ :=
  ∑ p ∈ P, t^(2+2*p.1-2*p.2) *
    ∑' o, I.siteWeight Y o • ∑ r ∈ S p o, I.poly p.1 p.2 r •
      FormalInput.pathPoly I ψ o r t

include D in
theorem oldTail_jet (Y : X') (P : Finset (ℕ × ℕ)) (hP : P ⊆ polyOrders)
    (hO : FiniteKernelRows I.siteWeight) (hB : OriginMass I R)
    (S : ∀ p : ℕ × ℕ, X → Finset (Fin p.2 → Site 0 0 × Site 0 0))
    {σ B T : ℝ} (hσ : 0 ≤ σ) (hB0 : 0 ≤ B)
    (hbox : ∀ p ∈ P, FamilyLe σ B (I.poly p.1 p.2))
    (hs : ∀ p ∈ P, ∀ o, ∀ r ∈ S p o, T ≤ polyLength r) :
    LiftFlatScore.JetAt 16 (fun z => oldTail I (φ z) Y P S (τ z)) x
      (3*Real.exp (-σ*T)*B*R^18000036) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  let A := 3*Real.exp (-σ*T)*B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hterm (p : ℕ × ℕ) (hp : p ∈ P) (o : X) :
      LiftFlatScore.JetAt 16 (fun z => ∑ r ∈ S p o,
        I.poly p.1 p.2 r • FormalInput.pathPoly I (φ z) o r (τ z)) x
        (A*R^18000024) :=
    old_family_tail_jet I φ τ x R D p (hP hp) o (S p o) hσ (hbox p hp) (hs p hp o)
  have hsite (p : ℕ × ℕ) (hp : p ∈ P) :
      LiftFlatScore.JetAt 16 (fun z => ∑' o, I.siteWeight Y o • ∑ r ∈ S p o,
        I.poly p.1 p.2 r • FormalInput.pathPoly I (φ z) o r (τ z)) x
        (A*R^18000025) := by
    let U := (hO Y).toFinset
    have hz (o : X) (ho : o ∉ U) : I.siteWeight Y o = 0 := by
      by_contra hn
      exact ho (Set.Finite.mem_toFinset (hO Y) |>.mpr hn)
    have hp' := jet_weighted_sum U
      (fun o z => I.siteWeight Y o • ∑ r ∈ S p o,
        I.poly p.1 p.2 r • FormalInput.pathPoly I (φ z) o r (τ z))
      (fun o => |I.siteWeight Y o|) (A*R^18000024)
      (fun o ho => by funext z; simp [hz o ho])
      (fun o _ => by simpa only [Real.norm_eq_abs] using (hterm p hp o).smul (I.siteWeight Y o))
    have hs' : ∑ o ∈ U, |I.siteWeight Y o| ≤ R := by
      have hh : (∑' o : X, |I.siteWeight Y o|) = ∑ o ∈ U, |I.siteWeight Y o| :=
        tsum_eq_sum (s := U) (fun o ho => by simp [hz o ho])
      exact hh ▸ hB.sites Y
    exact hp'.mono (by
      calc
        _ ≤ R*(A*R^18000024) := mul_le_mul_of_nonneg_right hs' (by positivity)
        _ = _ := by rw [show R^18000025 = R^18000024*R by rw [← pow_succ]]; ring)
  have hterm' (p : ℕ × ℕ) (hp : p ∈ P) :
      LiftFlatScore.JetAt 16 (fun z => (τ z)^(2+2*p.1-2*p.2) *
        ∑' o, I.siteWeight Y o • ∑ r ∈ S p o,
          I.poly p.1 p.2 r • FormalInput.pathPoly I (φ z) o r (τ z)) x
        (A*R^18000035) := by
    have hk : 2+2*p.1-2*p.2 ≤ 4 := by
      have hp' := hP hp
      simp only [polyOrders,Finset.mem_insert,Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl <;> decide
    have ht := jet_pow_mono (FormalInput.time_pow_jet I φ τ x R D _) hR
      (show 2*(2+2*p.1-2*p.2) ≤ 8 by omega)
    have hj := ht.mul (hsite p hp)
    apply hj.mono
    calc
      _ ≤ R * R^8 * (A*R^18000025) := by gcongr; exact D.composition.binom
      _ ≤ _ := by
        rw [show R^18000035 = R^(1+8+18000025)*R by rw [← pow_succ]]
        rw [pow_add,pow_add,pow_one]
        have hh : 1 ≤ R := hR
        exact (le_mul_of_one_le_right (by positivity) hh).trans_eq (by ring)
  have hsum := LiftFlatScore.JetAt.sum P hterm'
  apply hsum.mono
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (P.card:ℝ) ≤ R := by
    have hh := Finset.card_le_card hP
    rw [show polyOrders.card = 5 by decide] at hh
    have hh' : (P.card:ℝ) ≤ 5 := by exact_mod_cast hh
    have hb := D.composition.binom
    norm_num at hb
    linarith
  calc
    _ ≤ R*(A*R^18000035) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [show R^18000036=R^18000035*R by rw [← pow_succ]]; ring

end SigmaModel.LowExpansionAux


