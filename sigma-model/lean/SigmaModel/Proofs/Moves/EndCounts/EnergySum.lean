module

public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-! # Sums of regular energies and of increment matches (P2:L1186, L1726)

`IsRegularEnergy` and `IncrementMatch` are closed under sums, and weaken with a
larger constant, a smaller rate and a larger margin. General lemmas.
-/

public section

namespace SigmaModel.Compact

open CompactLocalCentres

private theorem exp_weight_le {C C' rate rate' x : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C')
    (hr : rate' ≤ rate) (hx : 0 ≤ x) :
    C * Real.exp (-rate * x) ≤ C' * Real.exp (-rate' * x) :=
  mul_le_mul hCC (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (hC.trans hCC)

theorem normalizedExtension_fun_add {X : Type*} {n : ℕ} {E : Type*} [AddZeroClass E]
    (U V : Config X n → E) :
    normalizedExtension (fun q => U q + V q) =
      fun v => normalizedExtension U v + normalizedExtension V v := by
  funext v
  unfold normalizedExtension
  split <;> simp

theorem jet_fun_add {X E : Type*} [Fintype X] [DecidableEq X] {n m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Config X n → E} {D : Set (Config X n)}
    (hD : IsOpen D) (hU : ContDiffOn ℝ (m : ℕ∞) (normalizedExtension U) (ambientChart D))
    (hV : ContDiffOn ℝ (m : ℕ∞) (normalizedExtension V) (ambientChart D))
    {q : Config X n} (hq : q ∈ D) (I : Fin m → X) (v : Fin m → Amb n) :
    jet (fun p => U p + V p) q I v = jet U q I v + jet V q I v := by
  have ho := (isOpen_ambientChart D hD).mem_nhds (ambientChart_coe D q hq)
  unfold jet
  rw [normalizedExtension_fun_add]
  change iteratedFDeriv ℝ m (normalizedExtension U + normalizedExtension V) _ _ = _
  rw [iteratedFDeriv_add_apply (hU.contDiffAt ho) (hV.contDiffAt ho)]
  rfl

theorem IsRegularEnergy.weaken {R n : ℕ} [NeZero R] {τ C C' rate rate' : ℝ}
    {U : Config (Site R R) n → ℝ} (h : IsRegularEnergy τ C rate U) (hC : 0 ≤ C)
    (hCC : C ≤ C') (hr : rate' ≤ rate) : IsRegularEnergy τ C' rate' U := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁, h₂, fun q hq m hm hm4 I v hv => ?_, fun q hq q' hq' m hm hm3 I v hv j s hs => ?_⟩
  · exact (h₃ q hq m hm hm4 I v hv).trans (exp_weight_le hC hCC hr (Nat.cast_nonneg _))
  · exact (h₄ q hq q' hq' m hm hm3 I v hv j s hs).trans
      (exp_weight_le hC hCC hr (Nat.cast_nonneg _))

theorem IsRegularEnergy.fun_add {R n : ℕ} [NeZero R] {τ C C' rate : ℝ}
    {U V : Config (Site R R) n → ℝ} (hU : IsRegularEnergy τ C rate U)
    (hV : IsRegularEnergy τ C' rate V) :
    IsRegularEnergy τ (C + C') rate (fun q => U q + V q) := by
  obtain ⟨u₁, u₂, u₃, u₄⟩ := hU
  obtain ⟨v₁, v₂, v₃, v₄⟩ := hV
  have hjet (m : ℕ) (hm : m ≤ 4) (q : Config (Site R R) n) (hq : q ∈ chart τ)
      (I : Fin m → Site R R) (v : Fin m → Amb n) :
      jet (fun p => U p + V p) q I v = jet U q I v + jet V q I v := by
    have hle : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    exact jet_fun_add (isOpen_chart τ) (u₁.of_le hle) (v₁.of_le hle) hq I v
  refine ⟨?_, fun g q hq => ?_, fun q hq m hm hm4 I v hv => ?_,
    fun q hq q' hq' m hm hm3 I v hv j s hs => ?_⟩
  · rw [normalizedExtension_fun_add]
    exact u₁.add v₁
  · change U (rotConfig g q) + V (rotConfig g q) = U q + V q
    rw [u₂ g q hq, v₂ g q hq]
  · rw [hjet m hm4 q hq, add_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (u₃ q hq m hm hm4 I v hv) (v₃ q hq m hm hm4 I v hv))
  · rw [hjet m (by omega) q hq, hjet m (by omega) q' hq', add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (u₄ q hq q' hq' m hm hm3 I v hv j s hs)
        (v₄ q hq q' hq' m hm hm3 I v hv j s hs))

theorem IncrementMatch.weaken {R R' n : ℕ} [NeZero R] [NeZero R'] {same : Bool}
    {τ C C' rate rate' : ℝ} {s₀ s₁ : ℕ} {U : Config (Site R R) n → ℝ}
    {U' : Config (Site R' R') n → ℝ} (h : IncrementMatch same τ C rate s₀ U U') (hC : 0 ≤ C)
    (hCC : C ≤ C') (hr : rate' ≤ rate) (hs : s₀ ≤ s₁) :
    IncrementMatch same τ C' rate' s₁ U U' := by
  intro A A' s hs₁ m hm q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hA hA' ha₀ ha₁
  refine (h A A' s (hs.trans hs₁) m hm q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hA hA' ha₀ ha₁).trans ?_
  have hcard : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  exact exp_weight_le (mul_nonneg hC hcard) (mul_le_mul_of_nonneg_right hCC hcard) hr
    (Nat.cast_nonneg _)

theorem IncrementMatch.fun_add {R R' n : ℕ} [NeZero R] [NeZero R'] {same : Bool}
    {τ C C' rate : ℝ} {s₀ : ℕ} {U V : Config (Site R R) n → ℝ}
    {U' V' : Config (Site R' R') n → ℝ} (hU : IncrementMatch same τ C rate s₀ U U')
    (hV : IncrementMatch same τ C' rate s₀ V V') :
    IncrementMatch same τ (C + C') rate s₀ (fun q => U q + V q) (fun q => U' q + V' q) := by
  intro A A' s hs m hm q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hA hA' ha₀ ha₁
  have h₁ := hU A A' s hs m hm q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hA hA' ha₀ ha₁
  have h₂ := hV A A' s hs m hm q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hA hA' ha₀ ha₁
  rw [show (U q₁ + V q₁ - (U q₀ + V q₀)) - (U' v₁ + V' v₁ - (U' v₀ + V' v₀)) =
    ((U q₁ - U q₀) - (U' v₁ - U' v₀)) + ((V q₁ - V q₀) - (V' v₁ - V' v₀)) by ring,
    add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end SigmaModel.Compact
