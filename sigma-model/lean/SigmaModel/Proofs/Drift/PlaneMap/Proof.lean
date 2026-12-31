module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Statements.Drift.MapRegularity
import SigmaModel.Proofs.Drift.PlaneMap.CorrectionLimits
import SigmaModel.Proofs.Drift.PlaneMap.MapLimit
import SigmaModel.Proofs.Drift.PlaneMap.Norms
import SigmaModel.Proofs.Obs.EdgeLift.Forms
import SigmaModel.Proofs.Obs.Grid.GridInstances

/-!
# DriftPlaneMap

The scalar Schur kernel and Gaussian correction limits assemble the plane map
of L2264–2277 and L2296–2302. The weighted bounds are those of L2317–2347.
-/

public section

open scoped ENNReal

namespace SigmaModel

namespace DriftPlaneMap

private theorem scalar_radius_mono {F : FormClass} {h a b : ℝ} {κ : Lattice → ℝ}
    (hab : a ≤ b) (hκ : IsDriftScalar F h a κ) : IsDriftScalar F h b κ := by
  obtain ⟨h₁, h₂, h₃, κ₀, h₄, h₅, h₆⟩ := hκ
  exact ⟨h₁, h₂, h₃, κ₀, h₄, h₅, h₆.trans (ENNReal.ofReal_le_ofReal hab)⟩

private theorem summable_lower_rate {ι : Type*} {κ r : ι → ℝ} {a b : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hab : a ≤ b)
    (h : Summable (fun i => |κ i| * Real.exp (b * r i))) :
    Summable (fun i => |κ i| * Real.exp (a * r i)) :=
  h.of_nonneg_of_le (fun _ => by positivity) fun i =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (hr i)))
      (abs_nonneg _)

private theorem summable_weighted_add {κ k w : Lattice → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hκ : Summable fun x => |κ x| * w x) (hk : Summable fun x => |k x| * w x) :
    Summable (fun x => |κ x + k x| * w x) := by
  apply (hκ.add hk).of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (hw x))
  intro x
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw x)

private theorem scalarize_entry {d : ℕ} (j : Fin d) (U : DriftTensor d Lattice 2)
    (hU : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Amb d) ℝ,
      ∀ w, U I w = A w)
    (hiso : IsDriftIsotropic U)
    (htr : ∀ z I w, U (fun a => z + I a) w = U I w)
    (I : Fin 2 → Lattice) (w : Fin 2 → Amb d) :
    U I w = U ![0, I 1 - I 0] (fun _ => EuclideanSpace.single j 1) *
      inner ℝ (w 0) (w 1) := by
  obtain ⟨A, hA⟩ := hU I
  have hAi (R : Amb d ≃ₗᵢ[ℝ] Amb d) (v : Fin 2 → Amb d) :
      A (fun a => R (v a)) = A v := by rw [← hA, ← hA, hiso R]
  let e : Fin 2 → Amb d := fun _ => EuclideanSpace.single j 1
  have hI : (fun a => -I 0 + I a) = ![0, I 1 - I 0] := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · simp
    · have hb : b = 0 := Subsingleton.elim _ _
      subst b
      change -I 0 + I 1 = I 1 - I 0
      abel
  have ht := htr (-I 0) I e
  rw [hI] at ht
  rw [hA, isotropic_bilinear j A hAi, ← hA, ← ht]

end DriftPlaneMap

open DriftPlaneMap in
theorem DriftPlaneMap.proof_of (hSchur : DriftSchurBounds.Stmt)
    (hRegularity : DriftMapRegularity.Stmt) : DriftPlaneMap.Stmt := by
  intro φ hφ F d hd
  obtain ⟨A, Lg, hGrid⟩ := GridInstances.proof φ hφ
  obtain ⟨cS, aS, hcS, haS, hS⟩ := hSchur φ hφ F
  obtain ⟨cR, aR, hcR, haR, haRF, hR⟩ := hRegularity φ hφ F d hd
  let c := min cS (cR / 2)
  have hc : 0 < c := lt_min hcS (by positivity)
  have hcRS : c ≤ cR := (min_le_right _ _).trans (by linarith)
  have hcSS : c ≤ 2 * cS := (min_le_left _ _).trans (by linarith)
  refine ⟨c, min aS aR, hc, lt_min haS haR, (min_le_right _ _).trans_lt haRF, ?_⟩
  intro h hh hh'
  obtain ⟨εS, _, hεS, _, LS, hS'⟩ := hS h hh (hh'.trans (min_le_left _ _))
  obtain ⟨εR, hεR, LR, hR'⟩ := hR h hh (hh'.trans (min_le_right _ _))
  refine ⟨min εS εR, lt_min hεS hεR, max Lg (max LS LR), ?_⟩
  intro L _ hL _ κ T t hκ hK hF hG hFi hGi
  have hg := (hGrid L ((le_max_left _ _).trans hL)).1
  have hκS := scalar_radius_mono (min_le_left εS εR) hκ
  have hκR := scalar_radius_mono (min_le_right εS εR) hκ
  obtain ⟨C, hC, _, hκ', _, hkSym, _, _⟩ :=
    (hS' L ((le_max_left LS LR).trans ((le_max_right Lg _).trans hL))).1 κ hκS
  let κ' := (ordinaryGrid φ L).nextForm C
  have heven (x : Lattice) : κ' (-x) = κ' x := by
    rw [← ObsEdgeLift.turn_twice]
    exact (hkSym (quarterTurn x)).1.trans (hkSym x).1
  have hκ₀ : Summable fun x => |κ x| := by
    have hu := summable_lower_rate (κ := κ) (fun x => show
      0 ≤ ∑ i : Fin 2, |(x i : ℝ)| by positivity) hh.le hκ.1
    simpa only [zero_mul, Real.exp_zero, mul_one] using hu
  have hκ'₀ : Summable fun x => |κ' x| := by
    have hu := summable_lower_rate (fun x => Real.sqrt_nonneg _) (show 0 ≤ 2 * cS by positivity) hκ'
    simpa only [zero_mul, Real.exp_zero, mul_one] using hu
  let r := fun x y : Lattice => euclNorm (y - x)
  let NF := (driftTensorNorm r h T.F).toReal
  let NG := (driftTensorNorm r h T.G).toReal
  let B := max NF NG + 1
  have hB : 0 < B := by
    have hn : 0 ≤ NF := ENNReal.toReal_nonneg
    dsimp only [B]
    linarith [le_max_left NF NG]
  have hBF : driftTensorNorm r h T.F ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hF.1.ne]
    exact ENNReal.ofReal_le_ofReal (by change NF ≤ B; dsimp only [B]; linarith [le_max_left NF NG])
  have hBG : driftTensorNorm r h T.G ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hG.1.ne]
    exact ENNReal.ofReal_le_ofReal (by change NG ≤ B; dsimp only [B]; linarith [le_max_right NF NG])
  obtain ⟨E, hE, hReg⟩ :=
    hR' L ((le_max_right LS LR).trans ((le_max_right Lg _).trans hL)) B hB
  have hInput (m : ℕ) (hm : m = 4 ∨ m = 6) :
      IsDriftTensor h (T.entry m) ∧ IsDriftTensor h (T.entry m) ∧
        driftTensorNorm r h (T.entry m) ≤ ENNReal.ofReal B ∧
        driftTensorNorm r h (T.entry m) ≤ ENNReal.ofReal B := by
    rcases hm with rfl | rfl
    · exact ⟨hF, hF, hBF, hBF⟩
    · exact ⟨hG, hG, hBG, hBG⟩
  have hCorrections (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) :
      ∃ D : Fin 2 → DriftTensor d Lattice m,
        IsDriftPlaneCorrections φ L T m D ∧
        ∀ p, driftTensorNorm r cR (D p) ≤ ENNReal.ofReal E := by
    obtain ⟨⟨D, a, ha, hPlane, hLine⟩, _⟩ :=
      hReg κ κ T T hκR hκR hK hK hInput m hm
    refine ⟨D 0, ?_, fun p => ?_⟩
    · have hmix : T.mix T 0 = T := by cases T; simp [DriftTensors.mix]
      rw [← hmix]
      exact hPlane 0 (by constructor <;> linarith)
    · simpa only [iteratedDeriv_zero, pow_zero, mul_one] using
        (hLine p).2.1 0 (by omega) 0 (by simp)
  obtain ⟨D₂, hD₂, hB₂⟩ := hCorrections 2 (.inl rfl)
  obtain ⟨D₄, hD₄, hB₄⟩ := hCorrections 4 (.inr (.inl rfl))
  obtain ⟨D₆, hD₆, hB₆⟩ := hCorrections 6 (.inr (.inr rfl))
  have hIsotropic {m : ℕ} {D : Fin 2 → DriftTensor d Lattice m}
      (hD : IsDriftPlaneCorrections φ L T m D) (p : Fin 2) : IsDriftIsotropic (D p) :=
    correction_limit_isotropic hD hFi hGi p
  have hTranslate {m : ℕ} {D : Fin 2 → DriftTensor d Lattice m}
      (hD : IsDriftPlaneCorrections φ L T m D) (p : Fin 2) (x : Lattice)
      (I : Fin m → Lattice) (w : Fin m → Amb d) :
      D p (fun a => x + I a) w = D p I w :=
    correction_limit_translate hK hF.2.2 hG.2.2 hD p x I w
  let j : Fin d := ⟨0, by omega⟩
  let k (p : Fin 2) (x : Lattice) := D₂ p ![0, x] (fun _ => EuclideanSpace.single j 1)
  have hk₂ (p : Fin 2) (I : Fin 2 → Lattice) (w : Fin 2 → Amb d) :
      D₂ p I w = k p (I 1 - I 0) * inner ℝ (w 0) (w 1) :=
    scalarize_entry j (D₂ p) (correction_limit_multilinear hD₂ p) (hIsotropic hD₂ p)
      (hTranslate hD₂ p) I w
  let κNew (x : Lattice) := κ' x + t * k 0 x + t ^ 2 * k 1 x
  let FNew : DriftTensor d Lattice 4 := fun I w => D₄ 0 I w + t * D₄ 1 I w
  refine ⟨⟨convKer κNew, FNew, D₆ 1⟩, ?_, ?_, ?_, ?_, hIsotropic hD₆ 1, κNew, rfl, ?_⟩
  · exact map_limit_from_corrections hg hκ₀ hC hκ'₀ heven T hK t hh hF hG
      D₂ D₄ D₆ hD₂ hD₄ hD₆ k hk₂
  · refine ⟨?_, ?_, fun x I w => ?_⟩
    · simpa only [one_mul] using
        (tensor_combination_bound hcRS hE.le (D₄ 0) (D₄ 1)
          (hB₄ 0) (hB₄ 1) 1 t).trans_lt ENNReal.ofReal_lt_top
    · intro I
      obtain ⟨A₀, hA₀⟩ := correction_limit_multilinear hD₄ 0 I
      obtain ⟨A₁, hA₁⟩ := correction_limit_multilinear hD₄ 1 I
      exact ⟨A₀ + t • A₁, fun w => by simp [FNew, hA₀, hA₁, smul_eq_mul]⟩
    · simp only [FNew, hTranslate hD₄]
  · refine ⟨?_, correction_limit_multilinear hD₆ 1, hTranslate hD₆ 1⟩
    simpa only [zero_mul, one_mul, zero_add] using
      (tensor_combination_bound hcRS hE.le (D₆ 0) (D₆ 1)
        (hB₆ 0) (hB₆ 1) 0 1).trans_lt ENNReal.ofReal_lt_top
  · intro R I w
    simp only [FNew, hIsotropic hD₄ _ R I w]
  · have h₁ := summable_lower_rate (fun x => Real.sqrt_nonneg _) hcSS hκ'
    have h₂ := scalar_slice_summable j hcR (by positivity)
      (fun I w => t * D₂ 0 I w + t ^ 2 * D₂ 1 I w)
      (tensor_combination_bound le_rfl hE.le (D₂ 0) (D₂ 1) (hB₂ 0) (hB₂ 1) t (t ^ 2))
    have h₃ := summable_lower_rate (fun x => Real.sqrt_nonneg _) (min_le_right cS (cR / 2)) h₂
    have hsum := summable_weighted_add (fun x => (Real.exp_pos (c * euclNorm x)).le) h₁ h₃
    simpa only [κNew, ← add_assoc, k] using hsum

end SigmaModel
