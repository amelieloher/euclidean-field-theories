module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Statements.Stiff.Regular
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleSecond
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Errors

/-!
# `RegularJetEstimate`: the estimate for one set of data

P2:L2596–2601 and L2735–2737, for one grid and one set of data, from the bounds which the main
theorem supplies: the Gaussian free energy of the scaled potential, the jets of the free energy
at the constant field and of the difference to the output, and the decay of the finite map.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Matrix

namespace SigmaModel.RegularJetEstimate

variable {g : Grid} {d : ℕ}

/-- The normalized extension of a difference is the difference of the normalized extensions. -/
theorem normalizedExtension_sub {X : Type*} {n : ℕ} (U V : Config X n → ℝ) :
    normalizedExtension (fun q => U q - V q) =
      fun v => normalizedExtension U v - normalizedExtension V v := by
  funext v
  unfold normalizedExtension
  by_cases h : ∀ x, v x ≠ 0
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h, sub_self]

/-- Pole jets are additive on functions which are smooth at the constant field. -/
theorem poleJet_add_sub {Y : Type} [Fintype Y] [DecidableEq Y] {m : ℕ}
    (F A : Config Y (d+1) → ℝ)
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension F) (fun _ => (poleSpin d : Amb (d+1))))
    (hA : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension A) (fun _ => (poleSpin d : Amb (d+1))))
    (I : Fin m → Y) (v : Fin m → Amb d) :
    poleJet F I v = poleJet A I v + poleJet (fun q => F q - A q) I v := by
  have hm : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hc (Φ : Config Y (d+1) → ℝ)
      (h : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension Φ) (fun _ => (poleSpin d : Amb (d+1)))) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun u => normalizedExtension Φ (chartField u))
        (0 : Y → Amb d) := by
    rw [← chartField_zero] at h
    exact h.comp 0 contDiffAt_chartField
  have hH : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => F q - A q))
      (fun _ => (poleSpin d : Amb (d+1))) := by
    rw [normalizedExtension_sub]
    exact hF.sub hA
  have h1 : (fun u : Y → Amb d => normalizedExtension F (chartField u)) =
      fun u => normalizedExtension A (chartField u) +
        normalizedExtension (fun q => F q - A q) (chartField u) := by
    funext u
    rw [normalizedExtension_sub]
    ring
  change iteratedFDeriv ℝ m (fun u => normalizedExtension F (chartField u)) 0
      (fun i => Pi.single (I i) (v i)) =
    iteratedFDeriv ℝ m (fun u => normalizedExtension A (chartField u)) 0
      (fun i => Pi.single (I i) (v i)) +
    iteratedFDeriv ℝ m (fun u => normalizedExtension (fun q => F q - A q) (chartField u)) 0
      (fun i => Pi.single (I i) (v i))
  rw [h1, fun_iteratedFDeriv_add_apply ((hc A hA).of_le hm) ((hc _ hH).of_le hm)]
  rfl

/-- At order two the pole jet of the output is its scalar Hessian. -/
theorem poleJet_two_output (D : ConditionalData g d) (θ : ℝ) (hθ : θ ≠ 0)
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => θ * D.output θ V))
      (fun _ : g.Y => (poleSpin d : Amb (d+1))))
    (K' : Matrix g.Y g.Y ℝ) (hK : IsScalarHessian (D.output θ) K')
    (Y Z : g.Y) (e : Amb d) (he : ‖e‖ = 1) :
    poleJet (fun V => θ * D.output θ V) ![Y, Z] (fun _ => e) = θ * K' Y Z := by
  have hv : (fun _ : Fin 2 => e) = ![e, e] := by
    funext i
    fin_cases i <;> rfl
  have ht : poleEmbed d e ∈ Bg.SpinTangent (poleSpin d) := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ (EuclideanSpace.single (0 : Fin (d+1)) (1 : ℝ)) (poleEmbed d e) = 0
    rw [EuclideanSpace.inner_single_left]
    simp [poleEmbed]
  have h1 := hK (poleSpin d) Y Z ⟨poleEmbed d e, ht⟩ ⟨poleEmbed d e, ht⟩
  have h2 : inner ℝ (poleEmbed d e) (poleEmbed d e) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, (poleEmbed d).norm_map, he, one_pow]
  rw [h2, mul_one] at h1
  have hO : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (D.output θ))
      (fun _ : g.Y => (poleSpin d : Amb (d+1))) := by
    have h3 := hF.const_smul θ⁻¹
    rw [normalizedExtension_const_mul] at h3
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    simp [hθ]
  rw [hv, poleJet_two _ hF, ← h1]
  unfold jet
  rw [normalizedExtension_const_mul]
  have h4 : ContDiffAt ℝ (2 : ℕ) (normalizedExtension (D.output θ))
      (fun _ : g.Y => (poleSpin d : Amb (d+1))) :=
    hO.of_le (WithTop.coe_le_coe.mpr le_top)
  have h5 := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := θ) h4
  simp only [smul_eq_mul] at h5
  rw [h5]
  rfl

/-- The estimate for one set of data. -/
theorem errors_of_data (hd : 1 ≤ d) (D : ConditionalData g d) (hb : 1 ≤ D.b)
    {U : Set (g.Y × Fin d → ℝ)} {γ : ℝ} (hfam : EuclidFamily U D.scaledW γ) (h0 : 0 ∈ U)
    (G1 G2 : (g.Y × Fin d → ℝ) → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) G1)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) G2)
    (hG : ∀ v, driftGaussianTerms (g.Q D.φ) D.tensors
      (Matrix.of D.tensors.K + (g.Q D.φ)ᵀ * g.Q D.φ)⁻¹ v =
        (G1 ((fieldEquiv g.Y d).symm v), G2 ((fieldEquiv g.Y d).symm v)))
    (h6 : iteratedFDeriv ℝ 6 G1 0 = 0) {CG : ℝ} (hCG : 0 ≤ CG)
    (hF : ∀ m : ℕ, 1 ≤ m → m ≤ 6 → ∀ label : Fin m → g.Y × Fin d,
      |euclidParamPartial (fun θ => euclidFreeEnergy 1 (D.scaledW θ)) (List.ofFn label) 0 -
        euclidParamPartial (fun θ => (∑ k, ∑ l, θ k * D.schurMatrix k l * θ l)/2 +
          D.b⁻¹ * G1 θ + D.b⁻¹^2 * G2 θ) (List.ofFn label) 0| ≤ CG * D.b⁻¹^3)
    (hA : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K)
    {CM CA CF c₁ K ρ rate : ℝ} (hCM : 0 ≤ CM) (hCA : 0 ≤ CA) (hCF : 0 ≤ CF) (hc₁ : 0 ≤ c₁)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hr : rate ≤ ρ/24)
    (hS : ∀ Y Z, |GridSchur g D.φ D.incoming.K Y Z| ≤ CM * Real.exp (-ρ * siteDist Y Z))
    (hcorr : ∀ m : ℕ, m = 2 ∨ m = 4 ∨ m = 6 → ∀ (I : Fin m → g.Y) (v : Fin m → Amb d),
      (∀ i, ‖v i‖ ≤ 1) →
      |(driftFiniteCorrections (g.Q D.φ) D.tensors m).1 I v| +
        |(driftFiniteCorrections (g.Q D.φ) D.tensors m).2 I v| ≤
          CM * Real.exp (-ρ * diameter I))
    (hAjet : ∀ k, 1 ≤ k → k ≤ 6 → ∀ (J : Fin k → g.Y) (u : Fin k → Amb (d+1)),
      (∀ i, ‖u i‖ ≤ 1) →
      |jet (D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none) (fun _ => poleSpin d)
        J u| ≤ CA * Real.exp (-ρ * diameter J))
    (θ : ℝ) (hθ : θ ≠ 0)
    (hFs : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => θ * D.output θ V))
      (fun _ : g.Y => (poleSpin d : Amb (d+1))))
    (hHjet : ∀ k, 1 ≤ k → k ≤ 6 → ∀ (J : Fin k → g.Y) (u : Fin k → Amb (d+1)),
      (∀ i, ‖u i‖ ≤ 1) →
      |jet (fun V => θ * D.output θ V -
          D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none V) (fun _ => poleSpin d)
        J u| ≤ CF * Real.exp (-c₁ * D.b) * Real.exp (-ρ * diameter J))
    (hP : ∀ k, 1 ≤ k → k ≤ 3 → ∀ Φ : Config g.Y (d+1) → ℝ,
      ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension Φ) (fun _ => (poleSpin d : Amb (d+1))) →
      ∀ B r : ℝ, 0 ≤ B → 0 ≤ r →
      (∀ k', 1 ≤ k' → k' ≤ 2*k → ∀ (J : Fin k' → g.Y) (u : Fin k' → Amb (d+1)),
        (∀ j, ‖u j‖ ≤ 1) →
        |jet Φ (fun _ => poleSpin d) J u| ≤ B * Real.exp (-r * diameter J)) →
      ∀ (I : Fin (2*k) → g.Y) (w : Fin (2*k) → Amb d), (∀ i, ‖w i‖ ≤ 1) →
        |poleJet Φ I w| ≤ K * (B * Real.exp (-r * diameter I)))
    (hsmall : K * CF * Real.exp (-c₁ * D.b) ≤ D.b⁻¹^3)
    (hC₂ : K*CA + K*CF + 2*CM ≤ D.b^3)
    (K' : Matrix g.Y g.Y ℝ) (hK' : IsScalarHessian (D.output θ) K') :
    RegularJetErrors D θ ((d:ℝ)^6 * CG + 1 + CM) rate K' := by
  have hb0 : 0 < D.b := lt_of_lt_of_le one_pos hb
  set A := D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none with hAdef
  set F := fun V => θ * D.output θ V with hFdef
  set C1 := (d:ℝ)^6 * CG + 1 with hC1def
  have hC1 : 1 ≤ C1 := le_add_of_nonneg_left (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) hCG)
  have hAs : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension A)
      (fun _ : g.Y => (poleSpin d : Amb (d+1))) := (freeEnergy_pole D hb0 hfam h0).1
  have hHs : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => F V - A V))
      (fun _ : g.Y => (poleSpin d : Amb (d+1))) := by
    rw [normalizedExtension_sub]
    exact hFs.sub hAs
  have key : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ (I : Fin (2*k) → g.Y) (v : Fin (2*k) → Amb d),
      (∀ i, ‖v i‖ ≤ 1) →
      |poleJet F I v - driftFiniteMap (g.Q D.φ) D.tensors D.b⁻¹ (2*k) I v| ≤
        C1 * D.b ^ ((k:ℝ) - 4 + 1/4) * Real.exp (-rate * diameter I) := by
    intro k hk hk3 I v hv
    have hdiam : (0 : ℝ) ≤ diameter I := Nat.cast_nonneg _
    have hbk : D.b^(k-1) * D.b⁻¹^3 = D.b ^ ((k:ℝ) - 4) := by
      rw [← Real.rpow_natCast D.b (k-1), ← Real.rpow_natCast D.b⁻¹ 3, Real.inv_rpow hb0.le,
        ← Real.rpow_neg hb0.le, ← Real.rpow_add hb0]
      congr 1
      rw [Nat.cast_sub hk]
      push_cast
      ring
    have hPA := hP k hk hk3 A hAs CA ρ hCA hρ
      (fun k' h1' h2' J u hu => hAjet k' h1' (by omega) J u hu) I v hv
    have hPH := hP k hk hk3 (fun V => F V - A V) hHs (CF * Real.exp (-c₁ * D.b)) ρ
      (mul_nonneg hCF (Real.exp_nonneg _)) hρ
      (fun k' h1' h2' J u hu => hHjet k' h1' (by omega) J u hu) I v hv
    have hM := abs_driftFiniteMap_le D hb G1 G2 h1 h2 hG hA hCM hρ hS (2*k) I v hv (by omega)
      (hcorr (2*k) (by omega) I v hv)
    have hPM := abs_sub_driftFiniteMap D hb0 hfam h0 G1 G2 h1 h2 hG h6 hF k hk hk3 I v hv
    rw [hbk] at hPM
    rw [← hAdef] at hPM
    have hsplit := poleJet_add_sub F A hFs hAs I v
    set T := poleJet F I v
    set PA := poleJet A I v
    set PH := poleJet (fun V => F V - A V) I v
    set M := driftFiniteMap (g.Q D.φ) D.tensors D.b⁻¹ (2*k) I v
    have hex : Real.exp (-ρ * diameter I) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) hdiam
    have hex1 : Real.exp (-c₁ * D.b) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁) hb0.le
    have hPH1 : |PH| ≤ D.b ^ ((k:ℝ) - 4) := by
      have h3 : |PH| ≤ D.b⁻¹^3 := by
        refine hPH.trans (le_trans ?_ hsmall)
        have h4 : K * (CF * Real.exp (-c₁ * D.b) * Real.exp (-ρ * diameter I)) =
            (K * CF * Real.exp (-c₁ * D.b)) * Real.exp (-ρ * diameter I) := by ring
        rw [h4]
        exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hK hCF) (Real.exp_nonneg _)) hex
      refine h3.trans (le_trans ?_ hbk.le)
      exact le_mul_of_one_le_left (pow_nonneg (inv_nonneg.mpr hb0.le) _) (one_le_pow₀ hb)
    have hPH2 : |PH| ≤ K * CF * Real.exp (-ρ * diameter I) := by
      refine hPH.trans ?_
      rw [show K * CF * Real.exp (-ρ * diameter I) = K * (CF * Real.exp (-ρ * diameter I)) by
        ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hCF hex1) (Real.exp_nonneg _)) hK
    have htri : |T - M| ≤ |PA - M| + |PH| := by
      have h3 : T - M = (PA - M) + PH := by rw [hsplit]; ring
      rw [h3]
      exact abs_add_le _ _
    have hbound1 : |T - M| ≤ C1 * D.b ^ (-(4 - (k:ℝ))) := by
      rw [neg_sub]
      refine htri.trans ?_
      have h3 : (d:ℝ)^(2*k) * CG * D.b ^ ((k:ℝ) - 4) ≤ (d:ℝ)^6 * CG * D.b ^ ((k:ℝ) - 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by exact_mod_cast hd) (by omega)) hCG)
          (Real.rpow_nonneg hb0.le _)
      have h4 := add_le_add (hPM.trans h3) hPH1
      refine h4.trans_eq ?_
      rw [hC1def]
      ring
    have hbound2 : |T - M| ≤ (K*CA + K*CF + 2*CM) * Real.exp (-ρ * diameter I) := by
      have h3 : |T - M| ≤ |PA| + |PH| + |M| := by
        refine htri.trans ?_
        have h5 := abs_sub PA M
        linarith
      have h4 : |PA| ≤ K * CA * Real.exp (-ρ * diameter I) := by
        rw [mul_assoc]
        exact hPA
      refine h3.trans ((add_le_add (add_le_add h4 hPH2) hM).trans_eq ?_)
      ring
    have hfin := interpolate_bounds (x := |T - M|) (e := 4 - (k:ℝ)) (ρ := ρ)
      (D := (diameter I : ℝ)) (abs_nonneg _) hC1
      (add_nonneg (add_nonneg (mul_nonneg hK hCA) (mul_nonneg hK hCF))
        (mul_nonneg zero_le_two hCM)) hb
      (by
        have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith) hC₂ hbound1 hbound2
    rw [show -(4 - (k:ℝ)) + 1/4 = (k:ℝ) - 4 + 1/4 by ring] at hfin
    refine hfin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (zero_le_one.trans hC1) (Real.rpow_nonneg hb0.le _)))
    exact mul_le_mul_of_nonneg_right (neg_le_neg hr) hdiam
  refine ⟨fun m hm I v hv => ?_, fun Y Z => ?_⟩
  · obtain ⟨k, rfl, hk, hk3⟩ : ∃ k, m = 2*k ∧ 1 ≤ k ∧ k ≤ 3 := by
      rcases hm with rfl | rfl | rfl
      · exact ⟨1, rfl, le_rfl, by norm_num⟩
      · exact ⟨2, rfl, by norm_num, by norm_num⟩
      · exact ⟨3, rfl, by norm_num, le_rfl⟩
    have he : -((8:ℝ) - ((2*k : ℕ) : ℝ))/2 + 1/4 = (k:ℝ) - 4 + 1/4 := by
      push_cast
      ring
    rw [he]
    refine (key k hk hk3 I v hv).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hCM) (Real.rpow_nonneg hb0.le _)) (Real.exp_nonneg _)
  · set e : Amb d := EuclideanSpace.single ⟨0, hd⟩ 1 with hedef
    have he : ‖e‖ = 1 := by simp [hedef]
    have hT := key 1 le_rfl (by norm_num) ![Y, Z] (fun _ => e) (fun _ => he.le)
    have hTK := poleJet_two_output D θ hθ hFs K' hK' Y Z e he
    have hMS := abs_driftFiniteMap_two_sub D hb G1 G2 h1 h2 hG hA ![Y, Z] e he
      (hcorr 2 (Or.inl rfl) ![Y, Z] (fun _ => e) (fun _ => he.le))
    change |poleJet F ![Y, Z] (fun _ => e) -
      driftFiniteMap (g.Q D.φ) D.tensors D.b⁻¹ 2 ![Y, Z] (fun _ => e)| ≤ _ at hT
    change poleJet F ![Y, Z] (fun _ => e) = θ * K' Y Z at hTK
    change |driftFiniteMap (g.Q D.φ) D.tensors D.b⁻¹ 2 ![Y, Z] (fun _ => e) -
      GridSchur g D.φ D.incoming.K Y Z| ≤ _ at hMS
    change |θ * K' Y Z - GridSchur g D.φ D.incoming.K Y Z| ≤ _
    rw [hTK] at hT
    have hsd : siteDist Y Z ≤ diameter ![Y, Z] :=
      siteDist_le_diameter' ![Y, Z] 0 1
    have hds : diameter ![Y, Z] ≤ siteDist Y Z := diameter_two_le ![Y, Z]
    have hdiam : diameter ![Y, Z] = siteDist Y Z := le_antisymm hds hsd
    rw [hdiam] at hT hMS
    set M := driftFiniteMap (g.Q D.φ) D.tensors D.b⁻¹ 2 ![Y, Z] (fun _ => e)
    have hD0 : (0 : ℝ) ≤ siteDist Y Z := Nat.cast_nonneg _
    have hrate : rate ≤ ρ := hr.trans (by linarith)
    have h3 : D.b ^ (((1:ℕ):ℝ) - 4 + 1/4) ≤ D.b⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
    have h4 : Real.exp (-ρ * siteDist Y Z) ≤ Real.exp (-rate * siteDist Y Z) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrate) hD0)
    have h5 : |θ * K' Y Z - M| ≤ C1 * D.b⁻¹ * Real.exp (-rate * siteDist Y Z) :=
      hT.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hC1)) (Real.exp_nonneg _))
    have h6' : |M - GridSchur g D.φ D.incoming.K Y Z| ≤
        CM * D.b⁻¹ * Real.exp (-rate * siteDist Y Z) := by
      refine hMS.trans ?_
      rw [show CM * D.b⁻¹ * Real.exp (-rate * siteDist Y Z) =
        D.b⁻¹ * (CM * Real.exp (-rate * siteDist Y Z)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hCM)
        (inv_nonneg.mpr hb0.le)
    refine (abs_sub_le _ M _).trans ((add_le_add h5 h6').trans_eq ?_)
    rw [div_eq_mul_inv]
    ring

end SigmaModel.RegularJetEstimate
