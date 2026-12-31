module

public import SigmaModel.Proofs.Drift.ScalarWick.Formula
import SigmaModel.Proofs.Drift.FiniteDeterminant.Determinant
import SigmaModel.Proofs.Drift.MapFolding.FoldedPositivity
import SigmaModel.Proofs.Drift.FiniteSide.Grid
import SigmaModel.Proofs.Drift.FiniteSide.Scales
import SigmaModel.Proofs.Obs.Covariance.Covariance
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# DriftFiniteScalarWick.Stmt, L2238–2244 and L2257–2263.
The free anchor gives an area factor and the inconsistent closures pay
an exponential. The time-dependent precision is handled by the fixed
Gaussian conditional identity and the determinant coefficients.
-/

public section

open scoped Matrix ENNReal
namespace SigmaModel
open DriftScalarWick DriftMapFold DriftFiniteConditionalAux

private theorem covariance_data {g : StepGrid} {cs M : ℝ} (hcs : 0 < cs)
    (hside : 1 ≤ g.side) (hM : 0 ≤ M)
    (C : Lattice → Lattice → ℝ) (hC : KernelLe (fun x y => euclNorm (x-y)) cs C M M)
    (htr : ∀ x y a, C (x + g.mat *ᵥ a) (y + g.mat *ᵥ a) = C x y) :
    CovarianceData g (cs * g.side) M C := by
  constructor
  · intro x y
    have h := kernel_entry_weighted hC x y
    have h' : |C x y| ≤ M * Real.exp (-cs * euclNorm (x-y)) := by
      calc
        _ = (Real.exp (cs * euclNorm (x-y)) * |C x y|) *
            Real.exp (-cs * euclNorm (x-y)) := by
          rw [mul_comm (Real.exp _) |C x y|, mul_assoc, ← Real.exp_add]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    have hs : 0 < (g.side : ℝ) := by exact_mod_cast (show 0 < g.side by omega)
    have hsq : (1 : ℝ) ≤ (g.side : ℝ)^2 := by
      exact one_le_pow₀ (by exact_mod_cast hside)
    refine h'.trans ?_
    rw [show -(cs * (g.side : ℝ)) * euclNorm (x-y) / (g.side : ℝ) =
      -cs * euclNorm (x-y) by field_simp]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM hsq) (Real.exp_pos _).le
  · intro a x y
    simpa only [add_comm (g.mat *ᵥ a)] using htr x y a

private theorem scalar_area_setup (hCov : Covariance.Stmt) (d L : ℕ) [NeZero L]
    (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass)
    (h B : ℝ) (hh : 0 < h) (hB : 0 < B) (hL : 8 ≤ L) :
    ∃ H c : ℝ, 0 < H ∧ 0 < c ∧ ∀ (κ : Lattice → ℝ) (T : DriftSeries d Lattice),
      IsForm F κ → T.K 0 = convKer κ → IsDriftJetLocal h T →
      driftSeriesNorm h T ⟨0,0,0⟩ ≤ ENNReal.ofReal B →
      ∃ b₁ b₂ : ℝ, ∀ (s : ℕ) [NeZero s], 3 ≤ s →
        let P := Periods.square (L*s) (L*s)
        let Q := driftAverageMatrix (ordinaryGrid φ L) P (Periods.square s s)
        let f := fun t => driftFiniteEffectiveAction Q ((T.eval t).fold P) t 0
        |driftFiniteCoeff 1 f - (s : ℝ)^2*b₁| +
          |driftFiniteCoeff 2 f - (s : ℝ)^2*b₂| ≤ H * Real.exp (-c*s) := by
  classical
  let g := ordinaryGrid φ L
  obtain ⟨ag,hg⟩ := DriftFiniteSide.ordinary_grid_regular hφ hL
  obtain ⟨cs,M,hcs,hM,hcov⟩ := hCov ag F L
  let cb := cs * (L : ℝ)
  let c := min (cb/10) (h*L/1024)
  have hLr : 0 < (L : ℝ) := by positivity
  have hc : 0 < c := lt_min (by dsimp [cb]; positivity) (by positivity)
  have hcb : 9*c ≤ cb := by
    have hp : 0 < cb := by dsimp [cb]; positivity
    linarith [min_le_left (cb/10) (h*L/1024)]
  have hkin : 128*c / g.side < h/4 := by
    change 128*c / (L : ℝ) < h/4
    rw [div_lt_iff₀ hLr]
    have hm := min_le_right (cb/10) (h*L/1024)
    dsimp only [c]
    nlinarith only [hm, mul_pos hh hLr]
  have hside : 128*c / g.side * 5 < h := by
    change 128*c / (L : ℝ) * 5 < h
    have hm := min_le_right (cb/10) (h*L/1024)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hLr]
    dsimp only [c]
    nlinarith only [hm, mul_pos hh hLr]
  obtain ⟨D,hD,hvertices⟩ := series_vertex_families (d := d) hg
    (show 0 < 128*c by positivity) hh hB hside hkin
  have hd₀ : 0 < d := by omega
  obtain ⟨H₂,hH₂,hm₂⟩ := moment_area (d := d) (n := 2) (by decide) hd₀ hg hc hcb hM.le hD.le
  obtain ⟨H₄,hH₄,hm₄⟩ := moment_area (d := d) (n := 4) (by decide) hd₀ hg hc hcb hM.le hD.le
  obtain ⟨H₆,hH₆,hm₆⟩ := moment_area (d := d) (n := 6) (by decide) hd₀ hg hc hcb hM.le hD.le
  obtain ⟨H₂₂,hH₂₂,hp₂₂⟩ := pair_area (d := d) (n := 2) (l := 2)
    (by decide) hd₀ hg hc hcb hM.le hD.le
  obtain ⟨H₂₄,hH₂₄,hp₂₄⟩ := pair_area (d := d) (n := 2) (l := 4)
    (by decide) hd₀ hg hc hcb hM.le hD.le
  obtain ⟨H₄₂,hH₄₂,hp₄₂⟩ := pair_area (d := d) (n := 4) (l := 2)
    (by decide) hd₀ hg hc hcb hM.le hD.le
  obtain ⟨H₄₄,hH₄₄,hp₄₄⟩ := pair_area (d := d) (n := 4) (l := 4)
    (by decide) hd₀ hg hc hcb hM.le hD.le
  obtain ⟨E,ce,hE,hce,hdet⟩ := DriftFiniteDet.determinant_area hCov d φ hφ F h hh L hL B hB
  let H₁ := H₂+H₄
  let H' := H₂+H₄+H₆ + |(-1/2 : ℝ)| * (H₂₂+H₄₂+(H₂₄+H₄₄))
  let H := H₁+H'
  have hH : 0 ≤ H := by dsimp [H,H₁,H']; positivity
  let cf := min (c/2) ce
  refine ⟨1+H*(2/(c/2)^2)+E, cf, by positivity, lt_min (half_pos hc) hce, ?_⟩
  intro κ T hκ hK hT hN
  obtain ⟨_,C,hC,_,hCnorm,_,hCtr,_⟩ := hcov g hg rfl κ hκ
  have hCD : CovarianceData g cb M C :=
    covariance_data hcs (by change 1 ≤ L; omega) hM.le C hCnorm hCtr
  obtain ⟨V,hV⟩ := hvertices T hT hN
  have hpos (s : ℕ) [NeZero s] :
      let P := Periods.square (L*s) (L*s)
      let Q := driftAverageMatrix g P (Periods.square s s)
      (Matrix.of ((T.eval 0).fold P).K + Qᵀ*Q).PosDef ∧
      (Matrix.of ((T.eval 0).fold P).K + Qᵀ*Q)⁻¹ = Matrix.of (foldKernel P.lift P.proj C) := by
    intro P Q
    rw [zero_fold_K hh hT, hK]
    exact positive_fold hg hκ hC P (Periods.square s s) (ObsFold.square_coarse φ L s)
  have hPSD (s : ℕ) [NeZero s] :
      let P := Periods.square (L*s) (L*s)
      (Matrix.of (fun x y : Site (L*s) (L*s) × Fin d =>
        if x.2 = y.2 then foldKernel P.lift P.proj C x.1 y.1 else 0)).PosSemidef := by
    intro P
    apply drift_noise_posSemidef
    change (Matrix.of (foldKernel P.lift P.proj C)).PosSemidef
    rw [← (hpos s).2]
    exact (hpos s).1.inv.posSemidef
  have hp₁ := (hm₂ C hCD hPSD V.p₂ V.hp₂).add (hm₄ C hCD hPSD V.p₄ V.hp₄)
  have hq := ((hm₂ C hCD hPSD V.q₂ V.hq₂).add (hm₄ C hCD hPSD V.q₄ V.hq₄)).add
    (hm₆ C hCD hPSD V.q₆ V.hq₆)
  have hp := ((hp₂₂ C hCD hPSD V.p₂ V.p₂ V.hp₂ V.hp₂).add
    (hp₄₂ C hCD hPSD V.p₄ V.p₂ V.hp₄ V.hp₂)).add
    ((hp₂₄ C hCD hPSD V.p₂ V.p₄ V.hp₂ V.hp₄).add
      (hp₄₄ C hCD hPSD V.p₄ V.p₄ V.hp₄ V.hp₄))
  have hp₂ := hq.add (hp.smul (-1/2))
  obtain ⟨a₁,ha₁⟩ := hp₁
  obtain ⟨a₂,ha₂⟩ := hp₂
  obtain ⟨e₁,e₂,he⟩ := hdet κ T hκ hK hT hN
  refine ⟨a₁-e₁,a₂-e₂, fun s _ hs => ?_⟩
  let P := Periods.square (L*s) (L*s)
  let Q := Periods.square s s
  let R := driftAverageMatrix g P Q
  let Df := makeData hh T hT hg P Q (hpos s).1
  have hformula := scalar_time_formula hd₀ φ C (show 0 ≤ 128*c by positivity) V Df
    (hpos s).2 (hV P Q (ObsFold.square_coarse φ L s))
  have h₁ := ha₁ s
  have h₂ := ha₂ s
  have hdet' := he s hs
  let f := fun t => driftFiniteEffectiveAction R ((T.eval t).fold P) t 0
  let df := fun t => (d : ℝ)/2 * Real.log (Matrix.of ((T.eval t).fold P).K + Rᵀ*R).det
  change |driftFiniteCoeff 1 f-(s : ℝ)^2*(a₁-e₁)| +
    |driftFiniteCoeff 2 f-(s : ℝ)^2*(a₂-e₂)| ≤ _
  have h₁' : |driftFiniteCoeff 1 f-(s : ℝ)^2*(a₁-e₁)| ≤
      (s : ℝ)^2*H₁*Real.exp (-c*s) + |driftFiniteCoeff 1 df-(s : ℝ)^2*e₁| := by
    have hf := hformula.1
    change driftFiniteCoeff 1 f = _ - driftFiniteCoeff 1 df at hf
    rw [hf]
    convert (abs_sub _ _).trans (add_le_add h₁ le_rfl) using 2
    ring
  have h₂' : |driftFiniteCoeff 2 f-(s : ℝ)^2*(a₂-e₂)| ≤
      (s : ℝ)^2*H'*Real.exp (-c*s) + |driftFiniteCoeff 2 df-(s : ℝ)^2*e₂| := by
    have hf := hformula.2
    change driftFiniteCoeff 2 f = _ - driftFiniteCoeff 2 df at hf
    rw [hf]
    convert (abs_sub _ _).trans (add_le_add h₂ le_rfl) using 2
    ring
  have hdetr : |driftFiniteCoeff 1 df-(s : ℝ)^2*e₁| +
      |driftFiniteCoeff 2 df-(s : ℝ)^2*e₂| ≤ E * Real.exp (-ce*s) := hdet'
  have hb := add_le_add h₁' h₂'
  have hb' : _ ≤ (s : ℝ)^2*H*Real.exp (-c*s) + E*Real.exp (-ce*s) :=
    hb.trans (by dsimp [H]; linarith only [hdetr])
  refine hb'.trans ?_
  have hpow := DriftFiniteSide.absorb_side_power hc (Nat.cast_nonneg s) 2
  have hrate₁ : Real.exp (-(c/2)*(s : ℝ)) ≤ Real.exp (-cf*s) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg s))
  have hrate₂ : Real.exp (-ce*(s : ℝ)) ≤ Real.exp (-cf*s) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg s))
  calc
    _ = H*((s : ℝ)^2*Real.exp (-c*s)) + E*Real.exp (-ce*s) := by ring
    _ ≤ H*(2/(c/2)^2*Real.exp (-(c/2)*s)) + E*Real.exp (-ce*s) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by simpa using hpow) hH) le_rfl
    _ ≤ H*(2/(c/2)^2*Real.exp (-cf*s)) + E*Real.exp (-cf*s) := by gcongr
    _ ≤ _ := by nlinarith [Real.exp_pos (-cf*s)]

theorem DriftFiniteScalarWick.proof : DriftFiniteScalarWick.Stmt := by
  intro d hd φ hφ F
  refine ⟨1, zero_lt_one, fun h hh _ => ⟨8, le_rfl, fun L _ hL _ B hB => ?_⟩⟩
  exact scalar_area_setup Covariance.proof d L hd φ hφ F h B hh hB hL

end SigmaModel
