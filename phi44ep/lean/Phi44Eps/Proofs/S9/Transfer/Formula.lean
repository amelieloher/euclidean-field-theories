module

public import Phi44Eps.Proofs.S9.Transfer.Limit
import Phi44Eps.Proofs.S9.Transfer.Truncated

/-!
# The formula for the whole source

`transfer_formula`: for a family with `r ∂_r T_r = Θ_r` and a path with the properties `TransferPath`, `∂ˡT_b(h)[q] = E[∂ˡT_a(k_a)[w_a]] + ∫_a^b E[fullForcing_r] dr/r`.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed MeanIto

variable {l : ℕ} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} {Q : ℝ → Site → ℝ} {h : Field} {q : Fin l → Field} {𝓕 : Filtration ℝ m} {M k β : ℝ → Ω → Field} {w ρ : Fin l → ℝ → Ω → Field}
  {A : ℝ → Ω → ℝ} {T Θ : ℝ → SourceJet} {N N' p p' : ℕ} {ψ : ℕ → Site → ℝ} {κ : ℝ}

omit [IsProbabilityMeasure P] in
/-- The truncated forcing converges to the forcing, with a bound by a power of the amplitude. -/
theorem dominated_forcing (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (hl : 1 ≤ l) (hψ : IsCutSeq ψ) (hT : TameFamily T a b (l + 3) N) (hN : 5 * (l + 3) ≤ N) (hc : ∀ n, 1 ≤ n → n ≤ l + 2 → ∃ p, Control ψ (Set.Icc a b) T n N p)
    (hΘ : Control ψ (Set.Icc a b) Θ l N' p') (hN' : 4 * l ≤ N') (hQb : ∀ r ∈ Set.Icc a b, ∀ y, |Q r y| ≤ κ) :
    Dominated A (Set.Icc a b) (fun j r ω => cutForcing Q T Θ (ψ j) r (k r ω) (β r ω) (fun i => w i r ω) fun i => ρ i r ω) fun r ω => fullForcing Q T Θ r (k r ω) (β r ω) (fun i => w i r ω) fun i => ρ i r ω := by
  have hA := hX.one_le
  obtain ⟨p₀, c0⟩ := hc l hl (by omega)
  obtain ⟨p₁, c1⟩ := hc (l + 1) (by omega) (by omega)
  obtain ⟨p₂, c2⟩ := hc (l + 1 + 1) (by omega) (by omega)
  have c2' : Control ψ (Set.Icc a b) T (l + 1 + 1) (4 * l + 8) p₂ := c2.mono (by omega) le_rfl
  have h1 := (((dominated_tangent hX hψ hl hΘ hN').add hA ((dominated_trace hX hψ hl c2' le_rfl hQb).const_mul (-(1 / 2)))).add hA ((dominated_drift hX hψ hl c1 (by omega)).const_mul (-1))).add hA
    ((Dominated.sum hA univ fun i => dominated_response hX hψ hl c0 (by omega) i).const_mul (-1))
  have hK (j : ℕ) (r : ℝ) (hr : r ∈ Set.Icc a b) (y : Site × Site) : |Q r (y.1 - y.2) * ψ j y.1 * ψ j y.2| ≤ κ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hψ.mem j _).1, abs_of_nonneg (hψ.mem j _).1]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hψ.mem j _).1) (hψ.mem j _).2).trans ((mul_le_of_le_one_right (abs_nonneg _) (hψ.mem j _).2).trans (hQb r hr _))
  have e1 (j : ℕ) (r : ℝ) (hr : r ∈ Set.Icc a b) (ω : Ω) := cutForcing_eq (Q := Q) (T := T) (Θ := Θ) (r := r) (fun m hm _ h hh => hT.linear hr hm hh) (hΘ.linear r hr) hl (hψ.finite j) ((Control.wTrace hψ c2' hl fun r hr y => hK j r hr y).linear r hr)
    (k r ω) (β r ω) (fun i => w i r ω) fun i => ρ i r ω
  have e2 (r : ℝ) (ω : Ω) : fullForcing Q T Θ r (k r ω) (β r ω) (fun i => w i r ω) (fun i => ρ i r ω) = jetSeries (Θ r) (k r ω) (fun i => w i r ω) + -(1 / 2) * jetSeries (jetTrace (Q r) (T r)) (k r ω) (fun i => w i r ω) +
      -1 * jetSeries (T r) (k r ω) (snoc (fun i => w i r ω) (β r ω)) + -1 * ∑ i, jetSeries (T r) (k r ω) (Function.update (fun i => w i r ω) i (ρ i r ω)) := by
    rw [fullForcing]; ring
  refine ⟨fun j r hr => ?_, fun r hr ω => ?_, ?_⟩
  · exact (funext fun ω => e1 j r hr ω : (fun ω => cutForcing Q T Θ (ψ j) r (k r ω) (β r ω) (fun i => w i r ω) fun i => ρ i r ω) = _) ▸ h1.meas j r hr
  · rw [e2]
    exact (h1.tendsto r hr ω).congr fun j => (e1 j r hr ω).symm
  · obtain ⟨B, e, hB, h2⟩ := h1.bound
    exact ⟨B, e, hB, fun j r hr ω => by rw [e1 j r hr ω]; exact h2 j r hr ω⟩

theorem transfer_formula (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (ha : 0 < a) (hab : a ≤ b) (hl : 1 ≤ l) (hh : IsSource h) (hq : ∀ i, (q i).support.Finite) (hψ : IsCutSeq ψ) (hT : TameFamily T a b (l + 3) N) (hN : 5 * (l + 3) ≤ N)
    (hc : ∀ n, 1 ≤ n → n ≤ l + 2 → ∃ p, Control ψ (Set.Icc a b) T n N p) (hΘ : Control ψ (Set.Icc a b) Θ l N' p') (hN' : 4 * l ≤ N')
    (hd : ∀ r ∈ Set.Ioo a b, ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → HasDerivAt (fun r => T r l h q) (r⁻¹ * Θ r l h q) r)
    (hQ : ∀ r x, Q r (-x) = Q r x) (hQc : ∀ x, ContinuousOn (fun r => Q r x) (Set.Icc a b)) (hQb : ∀ r ∈ Set.Icc a b, ∀ y, |Q r y| ≤ κ) :
    Integrable (fun ω => jetSeries (T a) (k a ω) fun i => w i a ω) P ∧ (∀ r ∈ Set.Icc a b, Integrable (fun ω => fullForcing Q T Θ r (k r ω) (β r ω) (fun i => w i r ω) fun i => ρ i r ω) P) ∧
      IntervalIntegrable (fun r => (∫ ω, fullForcing Q T Θ r (k r ω) (β r ω) (fun i => w i r ω) (fun i => ρ i r ω) ∂P) / r) volume a b ∧
      T b l h q = (∫ ω, jetSeries (T a) (k a ω) (fun i => w i a ω) ∂P) + ∫ r in a..b, (∫ ω, fullForcing Q T Θ r (k r ω) (β r ω) (fun i => w i r ω) (fun i => ρ i r ω) ∂P) / r := by
  have hA := hX.one_le
  obtain ⟨p₀, c0⟩ := hc l hl (by omega)
  have hF := dominated_forcing hX hl hψ hT hN hc hΘ hN' hQb
  have hS := dominated_tangent hX hψ hl c0 (by omega)
  have haa : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hbb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨-, i1, i2, -⟩ := hS.mean hA hX.moments
  obtain ⟨-, i3, -, -⟩ := hF.mean hA hX.moments
  have hΘ' : ∃ (N' p : ℕ) (C : ℝ), 4 * l ≤ N' ∧ ∀ r ∈ Set.Ioo a b, JetBound (Θ r) l N' p C := by
    obtain ⟨C, hC⟩ := hΘ.bound
    exact ⟨N', p', C, hN', fun r hr => hC r (Set.Ioo_subset_Icc_self hr)⟩
  have hj (j : ℕ) := truncated_formula hX ha hab hl hT (by omega) hd hΘ' hQ hQc (hψ.finite j)
  obtain ⟨i4, i5⟩ := hF.integral ha hab hA hX.moments fun j => (hj j).1
  refine ⟨i1 a haa, i3, i4, ?_⟩
  have hf (j : ℕ) (h : Field) : (cutField (ψ j) h).support.Finite := (hψ.finite j).subset fun x hx => by
    rw [Function.mem_support, cutField] at hx
    exact left_ne_zero_of_mul hx
  -- the value at the initial source
  have hval : Tendsto (fun j => T b l (cutField (ψ j) h) fun i => cutField (ψ j) (q i)) atTop (𝓝 (T b l h q)) := by
    obtain ⟨A₀, hA₀, hh'⟩ := exists_growsBy hh
    obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ i x, |q i x| ≤ S * (siteWeight x ^ (p₀ + 4 * l))⁻¹ := by
      have h1 (i : Fin l) : ∃ S : ℝ, 0 ≤ S ∧ ∀ x, |q i x| ≤ S * (siteWeight x ^ (p₀ + 4 * l))⁻¹ := by
        have hw (x : Site) : 0 < siteWeight x ^ (p₀ + 4 * l) := pow_pos (siteWeight_pos _) _
        have h0 (x : Site) : 0 ≤ |q i x| * siteWeight x ^ (p₀ + 4 * l) := mul_nonneg (abs_nonneg _) (hw x).le
        refine ⟨∑ x ∈ (hq i).toFinset, |q i x| * siteWeight x ^ (p₀ + 4 * l), Finset.sum_nonneg fun x _ => h0 x, fun x => ?_⟩
        rw [← div_eq_mul_inv, le_div_iff₀ (hw x)]
        by_cases hx : q i x = 0
        · rw [hx, abs_zero, zero_mul]; exact Finset.sum_nonneg fun x _ => h0 x
        · exact Finset.single_le_sum (f := fun x => |q i x| * siteWeight x ^ (p₀ + 4 * l)) (fun x _ => h0 x) ((hq i).mem_toFinset.2 hx)
      choose S hS0 hS using h1
      exact ⟨∑ i, S i, fun i x => (hS i x).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hS0 i) (mem_univ i)) (inv_nonneg.2 (pow_nonneg (siteWeight_pos _).le _)))⟩
    have hS0 : 0 ≤ S := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hS ⟨0, hl⟩ 0)) (inv_pos.2 (pow_pos (siteWeight_pos _) _))
    have hv : Slots q (fun _ => S) 0 (p₀ + 4 * l) ⟨0, hl⟩ := ⟨hS _, fun i x => (hS i x).trans (mul_le_mul_of_nonneg_left (by rw [pow_zero]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_weight x))) hS0)⟩
    have h2 := c0.tendsto_series hψ hbb (g := 0) ⟨by omega, by omega⟩ hA₀ hh' hv
    rw [(jetSeries_eq_of_linear (hT.linear hbb hl hh) hq).2] at h2
    refine h2.congr fun j => ?_
    exact (jetSeries_eq_of_linear (hT.linear hbb hl (isSource_cutField (hψ.mem j) hh)) fun i => hf j _).2
  refine tendsto_nhds_unique hval (((i2 a haa).add i5).congr fun j => ?_)
  rw [(hj j).2]
  congr 1
  refine integral_congr_ae (.of_forall fun ω => ?_)
  exact (jetSeries_eq_of_linear (hT.linear haa hl (isSource_cutField (hψ.mem j) (isSource_of_growsBy (hX.grows a haa ω)))) fun i => hf j _).2

end Phi44Eps.Proofs.Transfer
