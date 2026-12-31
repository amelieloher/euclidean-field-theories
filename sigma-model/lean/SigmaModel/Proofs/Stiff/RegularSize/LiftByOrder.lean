module

public import SigmaModel.Proofs.Stiff.SpinLiftJets.Composite
public import SigmaModel.Proofs.Stiff.RegularSize.LocalContraction

/-! # Incoming remainder jets by derivative order (P2:L2643–2666) -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff ConditionalTaylor SpinLiftJets Filter Set

/-- The incoming part of the mixed jet is the jet of the composed fine read. -/
theorem fine_spin_comp_eq {K : Consts} {d : ℕ} (P : Pt K d)
    (F : Config P.g.X (d+1) → ℝ) :
    conditionalJet (P.D.spinLift P.V P.E (fun r => F r.1)) P.V P.z P.I P.v =
      iteratedFDeriv ℝ P.m (normalizedExtension F ∘ fun (p : P.Par) x => P.qx x p) P.p₀
        (fun i => P.dir i) := by
  have he : (fun p : P.Par => normalizedExtension
      (fun V' => P.D.spinLift P.V P.E (fun r => F r.1) V' p.2) p.1) =ᶠ[nhds P.p₀]
      (normalizedExtension F ∘ fun (p : P.Par) x => P.qx x p) := by
    filter_upwards [P.Q.isOpen.mem_nhds P.Q.mem] with p hp
    have hV := P.V_ne hp
    have hq := funext (q_unit_eq P p hV)
    rw [normalizedExtension, dite_eq_left hV, ConditionalData.spinLift, hq]
    rfl
  rw [← (he.iteratedFDeriv ℝ P.m).self_of_nhds]
  unfold conditionalJet
  congr 1
  funext i
  unfold Pt.dir
  cases P.I i <;> rfl

/-- The two admissible scales for the derivatives of the read. -/
theorem lift_admissible_scale {K : Consts} {d : ℕ} (P : Pt K d) :
    ∃ σ, Adm P σ ∧ cutLoss P.τ P.z P.I = (σ^P.m)⁻¹ := by
  classical
  by_cases h : ∃ x, (∃ i, P.I i = .inl x) ∧ P.τ/32 ≤ ‖euclidSite P.z x‖
  · exact ⟨P.τ, ⟨P.τ_pos, P.τ_le.trans (by norm_num), fun _ _ _ => Or.inl rfl⟩,
      by rw [cutLoss, ite_eq_left h]⟩
  · refine ⟨1, ⟨one_pos, le_rfl, fun x i hi => Or.inr ⟨rfl, ?_⟩⟩, ?_⟩
    · exact lt_of_not_ge fun hx => h ⟨x, ⟨i, hi⟩, hx⟩
    · rw [cutLoss, ite_eq_right h, one_pow, inv_one]

private theorem read_part_diameter {K : Consts} {d : ℕ} (P : Pt K d) {σ : ℝ} (hσ : Adm P σ)
    {k : ℕ} (hk : k ≤ 8) (J : Fin k → Fin P.m) (x : P.g.X) :
    (∑ i, (siteDist (P.g.index x) (P.lab (J i)) : ℝ)) ≤
      8 * (Qs P hσ).reach (P.g.index x) J := by
  have hh (i : Fin k) :
      (siteDist (P.g.index x) (P.lab (J i)) : ℝ) ≤ (Qs P hσ).reach (P.g.index x) J :=
    JetData.le_reach (Q := Qs P hσ) (z := P.g.index x) J i
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hh i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
    (JetData.reach_nonneg (Q := Qs P hσ) (z := P.g.index x) J))

/-- The mixed derivative of the read attaches every direction to its site. -/
theorem read_derivatives_by_order {K : Consts} (d : ℕ) (hr : 0 < K.r) :
    ∃ C ≥ 0, ∀ P : Pt K d, ∀ σ, ∀ _hσ : Adm P σ,
      let f := fun p : P.Par => fun x => P.qx x p
      ContDiffAt ℝ (↑(⊤ : ENat)) f P.p₀ ∧
      ∀ k ≤ 8, ∀ (J : Fin k → Fin P.m) x,
        ‖iteratedFDeriv ℝ k f P.p₀ (fun i => P.dir (J i)) x‖ ≤
          C*(σ^k)⁻¹ * Real.exp (-(K.r/8) * ∑ i, (siteDist (P.g.index x) (P.lab (J i)) : ℝ)) := by
  obtain ⟨C, hC, hq⟩ := qx_bd d K.χ K rfl
  refine ⟨C, hC, ?_⟩
  intro P σ hσ f
  have hσ0 := hσ.pos
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) f P.Q.U :=
    contDiffOn_pi.mpr fun x => (hq P σ hσ x).smooth
  have hf := hs.contDiffAt (P.Q.isOpen.mem_nhds P.Q.mem)
  refine ⟨hf, fun k hk J x => ?_⟩
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P.g.X => Amb (d+1))
    x).iteratedFDeriv_comp_left (hf.of_le (by simp)) (le_refl (k : WithTop ℕ∞))
  have h := (hq P σ hσ x).bound k hk J
  have hR := JetData.reach_nonneg (Q := Qs P hσ) (z := P.g.index x) J
  change ‖iteratedFDeriv ℝ k (fun p => P.qx x p) P.p₀ (fun i => P.dir (J i))‖ ≤
    C * σ^(0 - (k : ℤ)) * Real.exp (-K.r * max 0 ((Qs P hσ).reach (P.g.index x) J)) at h
  rw [max_eq_right hR, zero_sub, zpow_neg, zpow_natCast] at h
  have hle := read_part_diameter P hσ hk J x
  have he : Real.exp (-K.r * (Qs P hσ).reach (P.g.index x) J) ≤
      Real.exp (-(K.r/8) * ∑ i, (siteDist (P.g.index x) (P.lab (J i)) : ℝ)) := by
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hle hr.le])
  have h' := h.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hC (by positivity)))
  apply le_of_eq_of_le _ h'
  exact (congrArg (fun T => ‖T (fun i => P.dir (J i))‖) hproj).symm

/-- A composition estimate that uses only the incoming jet sizes at the orders involved. -/
theorem incoming_lift_order_bound {K : Consts} (d : ℕ) (hr : 0 < K.r) :
    ∃ C ≥ 0, ∀ P : Pt K d, 1 ≤ P.m → P.m ≤ 8 →
      ∀ (F : Config P.g.X (d+1) → ℝ) (q : Config P.g.X (d+1))
        (_hq : ∀ x, (q x : Amb (d+1)) = P.qx x P.p₀),
      ContDiffAt ℝ P.m (normalizedExtension F) (fun y => (q y : Amb (d+1))) →
      ∀ (A : ℕ → ℝ), (∀ j, 0 ≤ A j) →
      (∀ k, 1 ≤ k → k ≤ P.m → ∀ (Z : Fin k → P.g.X) (u : Fin k → Amb (d+1)), (∀ i, ‖u i‖ ≤ 1) →
        |jet F q Z u| ≤ A k * Real.exp (-(K.r/8) * diameter (P.g.index ∘ Z))) →
      let M := (C * ((P.g.L + 1 : ℝ)^2 * DriftHighPrediction.latticeExpSum (K.r/16)))
      |conditionalJet (P.D.spinLift P.V P.E (fun r => F r.1)) P.V P.z P.I P.v| ≤
        (∑ c : OrderedFinpartition P.m, A c.length * M^c.length) *
          cutLoss P.τ P.z P.I * Real.exp (-(K.r/32) * diameter (blockLabel P.g ∘ P.I)) := by
  obtain ⟨C, hC, hread⟩ := read_derivatives_by_order d hr
  refine ⟨C, hC, ?_⟩
  intro P hm₁ hm F q hq hF A hA hj M
  obtain ⟨σ, hσ, hcut⟩ := lift_admissible_scale P
  have hσ0 := hσ.pos
  obtain ⟨hf, hinner⟩ := hread P σ hσ
  let f := fun p : P.Par => fun x => P.qx x p
  have hq' : f P.p₀ = fun x => (q x : Amb (d+1)) := (funext hq).symm
  have hF' : ContDiffAt ℝ P.m (normalizedExtension F) (f P.p₀) := hq'.symm ▸ hF
  rw [fine_spin_comp_eq P F]
  change |iteratedFDeriv ℝ P.m (normalizedExtension F ∘ f) P.p₀ P.dir| ≤ _
  rw [comp_jet_partition_sum (f := f) (hf.of_le (by simp)) hF', hq', hcut]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  have hB := localized_comp_term P.legal (show 0 < K.r/8 by positivity)
    (hA c.length) F q P.lab f P.p₀ P.dir c (fun j => C*(σ^c.partSize j)⁻¹)
    (fun _ => by positivity) (hj _ (c.length_pos hm₁) c.length_le)
    (fun j => hinner _ ((c.partSize_le j).trans hm) (c.emb j))
  have hsum : ∑ j, c.partSize j = P.m := by
    have h := Fintype.card_congr c.equivSigma
    simpa only [Fintype.card_sigma, Fintype.card_fin] using h
  have he : (∏ j : Fin c.length, (σ^c.partSize j)⁻¹) = (σ^P.m)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have ha : K.r / 8 / 4 = K.r / 32 := by ring
  have hb : K.r / 8 / 2 = K.r / 16 := by ring
  refine hB.trans_eq ?_
  rw [ha, hb, Finset.prod_mul_distrib, he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show P.lab = blockLabel P.g ∘ P.I from rfl]
  simp only [M, mul_pow]
  ring

/-- A common size bound for the incoming orders through the requested order
is sufficient for the whole lifted jet. -/
theorem incoming_lift_size {K : Consts} (d : ℕ) (hr : 0 < K.r) (L : ℕ) :
    ∃ C > 0, ∀ P : Pt K d, P.g.L = L → 1 ≤ P.m → P.m ≤ 8 →
      ∀ F : Config P.g.X (d+1) → ℝ,
      ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension F) (ambientChart (chart P.τ)) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ q ∈ chart (P.τ/2), ∀ k, 1 ≤ k → k ≤ P.m →
        ∀ (Z : Fin k → P.g.X) (u : Fin k → Amb (d+1)), (∀ i, ‖u i‖ ≤ 1) →
          |jet F q Z u| ≤ A * Real.exp (-(K.r/8) * diameter (P.g.index ∘ Z))) →
      |conditionalJet (P.D.spinLift P.V P.E (fun r => F r.1)) P.V P.z P.I P.v| ≤
        C * A * cutLoss P.τ P.z P.I * Real.exp (-(K.r/32) * diameter (blockLabel P.g ∘ P.I)) := by
  obtain ⟨C₀, hC₀, h⟩ := incoming_lift_order_bound d hr
  let T : ℝ := C₀*((L+1 : ℝ)^2*DriftHighPrediction.latticeExpSum (K.r/16))
  let S : ℝ := ∑ k ∈ Finset.range 9, (Fintype.card (OrderedFinpartition k) : ℝ)
  have hT : 0 ≤ T := mul_nonneg hC₀
    (mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos (by positivity)).le)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(S+1)*(max 1 T)^8, by positivity, ?_⟩
  intro P hp hm hm₈ F hF A hA hb
  have hqn (x : P.g.X) : ‖P.qx x P.p₀‖ = 1 := P.norm_qx P.Q.mem x
  let q : Config P.g.X (d+1) := fun x => ⟨P.qx x P.p₀, by simpa using hqn x⟩
  have hq : q ∈ chart (P.τ/2) := (P.chart_and_means P.z q P.qx_base).1
  have hq' : q ∈ chart P.τ := fun e => (hq e).trans (by linarith [P.τ_pos])
  have hf := (CompactQuartic.smooth_at_config hF hq').of_le
    (show (P.m : WithTop ENat) ≤ (↑(⊤ : ENat) : WithTop ENat) by simp)
  have hcalc := h P hm hm₈ F q (fun _ => rfl) hf (fun _ => A) (fun _ => hA) (hb q hq)
  refine hcalc.trans ?_
  have hτ := P.τ_pos
  have hcut : 0 ≤ cutLoss P.τ P.z P.I := by
    unfold cutLoss
    split <;> positivity
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hcut) (Real.exp_nonneg _)
  have hcard : (Fintype.card (OrderedFinpartition P.m) : ℝ) ≤ S :=
    Finset.single_le_sum (f := fun k => (Fintype.card (OrderedFinpartition k) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  calc
    _ = ∑ c : OrderedFinpartition P.m, A * T^c.length := by dsimp only [T]; rw [hp]
    _ ≤ ∑ _ : OrderedFinpartition P.m, A*(max 1 T)^8 := by
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ hA
      exact (pow_le_pow_left₀ hT (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (c.length_le.trans hm₈))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (hcard.trans (le_add_of_nonneg_right zero_le_one))
        (by positivity : 0 ≤ A*(max 1 T)^8)).trans_eq (by ring)

end SigmaModel.RegularSizeEstimate
