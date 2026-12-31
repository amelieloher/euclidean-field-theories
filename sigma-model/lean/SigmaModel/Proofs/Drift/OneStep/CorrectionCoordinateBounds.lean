module

public import SigmaModel.Proofs.Drift.OneStep.CorrectionCoordinateSmooth
public import SigmaModel.Proofs.Drift.OneStep.CorrectionRayBounds
public import SigmaModel.Proofs.Drift.OneStep.CoordinateComparison

/-!
# Uniform first correction derivatives in localized coordinates

L2400–L2408, L2418. First correction directions have bounds in
the weighted entry norm. Mixed derivative bounds control the
change of the first derivative when the base data vary.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity

@[expose] noncomputable def squareCorrectionDirection {d L : ℕ} [NeZero L]
    {J : Type} [Fintype J] {h : ℝ} (φ : ℝ → ℝ) (s : ℕ)
    (S : CorrectionCoordinates d J h) (u v : J → ℝ) (m : ℕ) (p : Fin 2) :
    DriftTensor d (Site (s+3) (s+3)) m :=
  fun I w => deriv (fun t : ℝ => squareCorrections φ L s (S.input (u+t • v)) m p I w) 0

theorem square_correction_coordinate_bounds (hReg : DriftMapRegularity.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
          ∀ {J : Type} [Fintype J] [DecidableEq J] (S : CorrectionCoordinates d J h)
            (x y v : J → ℝ),
            (∀ t ∈ Set.Icc (0:ℝ) 1,
              let u := x+t • (y-x)
              IsDriftScalar F h 0 (S.scalar u) ∧
              driftTensorNorm (fun x y => euclNorm (y-x)) h (S.input u).F ≤ ENNReal.ofReal U ∧
              driftTensorNorm (fun x y => euclNorm (y-x)) h (S.input u).G ≤ ENNReal.ofReal U) →
            ∀ s m : ℕ, m = 2 ∨ m = 4 ∨ m = 6 → ∀ p : Fin 2,
              let V := squarePeriods s
              let D := squareCorrectionDirection (L := L) φ s S
              driftTensorNorm V.dist c (D x v m p) ≤ ENNReal.ofReal (C*S.budget v) ∧
              driftTensorNorm V.dist c (D y v m p-D x v m p) ≤
                ENNReal.ofReal (C*S.budget (y-x)*S.budget v) := by
  obtain ⟨c,h₁,hc,hh₁,ray⟩ := square_correction_ray_bounds hReg d hd φ hφ F
  obtain ⟨a,h₂,ha,hh₂,_,setup⟩ := scalar_parameters φ hφ F
  refine ⟨c,min h₁ h₂,hc,lt_min hh₁ hh₂,fun h hh hr => ?_⟩
  obtain ⟨L₁,ray⟩ := ray h hh (hr.trans (min_le_left _ _))
  obtain ⟨ε,R,hε,hR,L₂,setup⟩ := setup h hh (hr.trans (min_le_right _ _))
  refine ⟨max L₁ L₂,fun L _ hL U hU => ?_⟩
  obtain ⟨C,hC,ray⟩ := ray L ((le_max_left _ _).trans hL) U hU
  obtain ⟨Ag,hg,setup⟩ := setup L ((le_max_right _ _).trans hL)
  refine ⟨2*C,by positivity,?_⟩
  intro J _ _ S x y v hbase s m hm p V D
  let b (t : ℝ) := x+t • (y-x)
  have hSmooth (I : Fin m → Site (s+3) (s+3)) (w : Fin m → Amb d)
      (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ContDiffAt ℝ 2 (fun u => squareCorrections φ L s (S.input u) m p I w) (b t) :=
    correction_coordinate_smooth hg hh hε (div_pos ha (by exact_mod_cast NeZero.pos L))
      (show 0 ≤ R*(L:ℝ)^2 by positivity) setup S (b t) (hbase t ht).1 s m p I w 2
  constructor
  · refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
    have hbase₀ := hbase 0 (by simp)
    simp only [zero_smul,add_zero] at hbase₀
    obtain ⟨e,he,hRay⟩ := ray S x v hbase₀.1 hbase₀.2.1 hbase₀.2.2
    let E := Real.exp (c * ⨆ i : Fin m, ⨆ j : Fin m, V.dist (I i) (I j))
    have h := hRay s m hm p 1 (by decide)
    have hentry : ENNReal.ofReal (E * |iteratedDeriv 1 (fun t : ℝ =>
        squareCorrections φ L s (S.input (x+t • (e • v))) m p I w) 0|) ≤
        ENNReal.ofReal (C*(e*S.budget v)^1) := by
      refine le_trans ?_ h
      unfold driftTensorNorm
      exact le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
    have hb : 0 ≤ S.budget v := S.budget_nonneg _
    have h' := (ENNReal.ofReal_le_ofReal_iff
      (show 0 ≤ C*(e*S.budget v)^1 by positivity)).mp hentry
    simp only [iteratedDeriv_one,pow_one] at h'
    change E * |deriv (fun t => squareCorrections φ L s (S.input (x+t • (e • v))) m p I w) 0| ≤
      C*(e*S.budget v) at h'
    let f (t : ℝ) := squareCorrections φ L s (S.input (x+t • v)) m p I w
    have heq : (fun t : ℝ => squareCorrections φ L s (S.input (x+t • (e • v))) m p I w) =
        fun t => f (e*t) := by
      funext t
      dsimp only [f]
      rw [smul_smul,mul_comm t e]
    rw [heq,deriv_rescale_zero f e,abs_mul,abs_of_pos he] at h'
    change E * |D x v m p I w| ≤ 2*C*S.budget v
    have h'' : E * |D x v m p I w| ≤ C*S.budget v := by
      apply (mul_le_mul_iff_of_pos_left he).mp
      dsimp [D,squareCorrectionDirection]
      nlinarith only [h']
    exact h''.trans (by nlinarith [mul_nonneg hC.le hb])
  · refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
    let E := Real.exp (c * ⨆ i : Fin m, ⨆ j : Fin m, V.dist (I i) (I j))
    let f (u : J → ℝ) := E * squareCorrections φ L s (S.input u) m p I w
    have hE : 0 < E := Real.exp_pos _
    have hSmooth' (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ContDiffAt ℝ 2 f (b t) :=
      contDiffAt_const.mul (hSmooth I w t ht)
    have hShort (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (z : J → ℝ) :
        ∃ e : ℝ, 0 < e ∧ |iteratedDeriv 2 (fun r : ℝ => f (b t+r • (e • z))) 0| ≤
          C*(e*∑ j,S.B j*|z j|)^2 := by
      obtain ⟨e,he,hRay⟩ := ray S (b t) z (hbase t ht).1 (hbase t ht).2.1 (hbase t ht).2.2
      refine ⟨e,he,?_⟩
      have h := hRay s m hm p 2 (by decide)
      have hentry : ENNReal.ofReal (E * |iteratedDeriv 2 (fun r : ℝ =>
          squareCorrections φ L s (S.input (b t+r • (e • z))) m p I w) 0|) ≤
          ENNReal.ofReal (C*(e*S.budget z)^2) := by
        refine le_trans ?_ h
        unfold driftTensorNorm
        exact le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
      have hb : 0 ≤ C*(e*S.budget z)^2 := by positivity
      have h' := (ENNReal.ofReal_le_ofReal_iff hb).mp hentry
      dsimp only [f]
      rw [iteratedDeriv_const_mul_field,abs_mul,abs_of_pos hE]
      exact h'
    have h := coordinate_first_jet_bounds_nonneg S.B S.hB f x y v hC.le hSmooth' hShort
    dsimp only [f] at h
    simp only [deriv_const_mul_field,← mul_sub,abs_mul,abs_of_pos hE] at h
    simpa only [D,squareCorrectionDirection,Pi.sub_apply,E,CorrectionCoordinates.budget] using h

end SigmaModel.DriftMapOneStepBounds
