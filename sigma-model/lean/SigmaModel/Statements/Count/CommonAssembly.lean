module

public import SigmaModel.Statements.Count.Families
public import SigmaModel.Statements.Count.Common
public import SigmaModel.Statements.Drift.RateAssembly
public import SigmaModel.Statements.Drift.Scales

/-! # Assembly of l.count.common (L6762–L6945) -/

@[expose] public section

namespace SigmaModel

theorem hasPrefix_mono {n : ℕ} {K : StepRules} {s : StepScales n} {C C' β : ℝ} {b : ℕ → ℝ}
    {Y : ℕ → BulkPart ℝ n} {j : ℕ} (hC : C ≤ C') (h : K.HasPrefix s C β b Y j) :
    K.HasPrefix s C' β b Y j :=
  ⟨h.1, fun X hX => h.2 X ⟨hX.le, hX.compatible, fun i hi => (hX.long i hi).mono
    (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))⟩⟩

/-- The largest of three numbers. -/
noncomputable def kindMax (f : CountGridKind → ℝ) : ℝ :=
  max (f .ordinary) (max (f .plus) (f .minus))

theorem le_kindMax (f : CountGridKind → ℝ) (g : CountGridKind) : f g ≤ kindMax f := by
  cases g
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem familyLe_coefBound {σ : ℕ × ℕ → ℝ} {N : ℝ} {a : PolyCoef} (hσ : ∀ p, 0 < σ p)
    (h : InBox σ (fun _ => N) a) : CoefBound a (fun j m => σ (j, m)) N := fun p hp =>
  ⟨hσ p, fun S => h p hp S⟩

theorem countCommon (hKer : CountCommonKernels.Stmt) (hFam : CountCommonFamilies.Stmt)
    (hDens : CountCommonDensity.Stmt) (hStr : CountCommonStrength.Stmt)
    (hMir : CountCommonMirror.Stmt) (hRate : DriftRate.Stmt) (hExit : DriftNoExit.Stmt)
    (hCompare : DriftGridComparison.Stmt) (hGrid : DriftGridCalculus.Stmt)
    (hDist : DriftIntervalDistance.Stmt) : CountCommon.Stmt := by
  intro n hn φ hφ
  obtain ⟨𝒞, L₁, hval, hKer⟩ := hKer n φ hφ
  obtain ⟨L₂, hFam⟩ := hFam n hn 𝒞
  obtain ⟨L₃, hDens⟩ := hDens n hn φ hφ 𝒞
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨L₄, hL₄, hRate⟩ := hRate d (by omega) φ hφ 𝒞
  refine ⟨𝒞, max (max L₁ L₂) (max L₃ L₄), hval, fun L hL hL2 hdy => ?_⟩
  have h1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have h2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have h3 : L₃ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have h4 : L₄ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hev : Even L := by
    obtain ⟨k, rfl⟩ := hdy
    cases k with
    | zero => omega
    | succ k => exact ⟨2 ^ k, by rw [pow_succ]; ring⟩
  have : NeZero L := ⟨by omega⟩
  obtain ⟨T, a, C, ρ, ha, hC, hρ, hρ1, hT, hd⟩ := hKer L h1 hev
  obtain ⟨σ, 𝒜, C₁, ρ₁, hσ, hC₁, hρ₁, hρ₁1, hFam⟩ := hFam φ L h2 a C ρ ha hC hρ hρ1
  have fam := fun g h => hFam g h (T g) (T h) (hT g) (hT h) (hd g h)
  obtain ⟨U, hU1, hU2⟩ : ∃ U : ℝ, C₁ ≤ U ∧ ∑ p ∈ polyOrders, |𝒜 p| ≤ U :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hcoef : ∀ g i, CoefBound ((T g).formal.poly i) (fun j m => σ (j, m)) U := fun g i p hp =>
    ⟨(hσ p).1, fun S => (((fam g g).1 i).1.coefBound (fun p => (hσ p).1) p hp).2 S |>.trans hU2⟩
  choose Cd Pd Kd hCd hPd hKd hDens using fun g => hDens L h3 hL2 g (T g) (hT g) _ U (hcoef g)
  obtain ⟨Cr, ρr, hRate⟩ := hRate L h4 hdy
  have rate := hRate (T .ordinary).formal _ _ _ _ U (hT .ordinary).1
    ((hT .ordinary).2.1.trans (funext fun i => by cases i <;> rfl)) (hT .ordinary).2.2.1
    (hT .ordinary).2.2.2 (hcoef .ordinary)
    fun i => ((fam .ordinary .ordinary).1 i).2.2.trans hU1
  obtain ⟨C₂, hC₂, hStr⟩ := hStr (d + 1) L hn hL2 C₁ ρ₁ hC₁ hρ₁ hρ₁1
  obtain ⟨ρm, hρa, hρb, hρm1⟩ : ∃ ρm : ℝ, ρ ≤ ρm ∧ ρ₁ ≤ ρm ∧ ρm < 1 :=
    ⟨_, le_max_left _ _, le_max_right _ _, max_lt hρ1 hρ₁1⟩
  obtain ⟨Cm, hCm0, hCmU, hCmC, hCm1, hCm2⟩ : ∃ Cm : ℝ, kindMax Cd ≤ Cm ∧ U ≤ Cm ∧ C ≤ Cm ∧
      C₁ ≤ Cm ∧ C₂ ≤ Cm := ⟨max (max (kindMax Cd) U) (max C (max C₁ C₂)),
    (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  have hCmd : ∀ g, Cd g ≤ Cm := fun g => (le_kindMax Cd g).trans hCm0
  have hCm3 : 3 ≤ Cm := (hCd .ordinary).trans (hCmd _)
  have hρm : 0 < ρm := hρ.trans_le hρa
  have d1 : ∀ g h i, 0 < i → (T g).DiffLe (T h) (ordinaryGrid φ L) i a (Cm * ρm ^ i) := by
    intro g h i hi
    have e : C * ρ ^ i ≤ Cm * ρm ^ i :=
      mul_le_mul hCmC (pow_le_pow_left₀ hρ.le hρa i) (pow_nonneg hρ.le i) (by linarith)
    have := hd g h i hi
    exact ⟨formDistLe_mono le_rfl e this.form, edgeCoef_distLe_mono le_rfl e this.root,
      stepOps_distLe_mono le_rfl e this.ops⟩
  have d2 : ∀ g h i, 0 < i → CoefBound ((T g).formal.poly i - (T h).formal.poly i)
      (fun j m => σ (j, m)) (Cm * ρm ^ i) := by
    intro g h i hi
    have e : C₁ * ρ₁ ^ i ≤ Cm * ρm ^ i :=
      mul_le_mul hCm1 (pow_le_pow_left₀ hρ₁.le hρb i) (pow_nonneg hρ₁.le i) (by linarith)
    exact familyLe_coefBound (fun p => (hσ p).1) fun p hp =>
      familyLe_mono e ((fam g h).2.1 i hi p hp)
  have d3 : ∀ g i, CoefBound ((T g).formal.poly i) (fun j m => σ (j, m)) Cm := fun g i p hp =>
    ⟨(hcoef g i p hp).1, fun S => ((hcoef g i p hp).2 S).trans hCmU⟩
  refine ⟨T, fun j m => σ (j, m), a, Cm, ρm, kindMax Pd, kindMax Kd, ha, hCm3, hρm, hρm1,
    (hPd .ordinary).trans_le (le_kindMax Pd _), (hKd .ordinary).trans_le (le_kindMax Kd _),
    fun g => ⟨hT g, d3 g⟩, fun g h i hi => ⟨d1 g h i hi, d2 g h i hi⟩, fun P Dlog hP hD => ?_⟩
  have hP0 : 0 < P := by linarith [hPd .ordinary, le_kindMax Pd .ordinary]
  have hDg : ∀ g, Kd g * P + 2 < Dlog := fun g => by
    have := mul_le_mul_of_nonneg_right (le_kindMax Kd g) hP0.le
    linarith
  have hD0 : 0 ≤ Dlog := by
    have := mul_pos (hKd .ordinary) hP0
    linarith [hDg .ordinary]
  choose Hd Ed hHd hEd hDens using fun g => hDens g P Dlog ((le_kindMax Pd g).trans hP) (hDg g)
  obtain ⟨H₁, hH₁, hExit⟩ := hExit (d + 1) L hn hL2 _ _ _ _ rate Dlog (Ed .ordinary) hD0
    (hEd _).le
  obtain ⟨H₂, C₃, hH₂, hC₃, hCompare⟩ := hCompare (d + 1) L hn hL2 _ _ _ _ rate Dlog
    (Ed .ordinary) hD0 (hEd _).le
  obtain ⟨C₄, H₃, hC₄, hH₃, hDist⟩ := hDist (d + 1) L hn hL2 C₃ hC₃.le
  obtain ⟨C₅, H₄, _, hH₄, hGrid⟩ := hGrid (d + 1) L hn hL2 0 le_rfl
  obtain ⟨H₅, hH₅, hStr⟩ := hStr Dlog (kindMax Ed) C₄ hD0
    ((hEd .ordinary).le.trans (le_kindMax Ed _)) hC₄.le
  let H₀ := max (kindMax Hd) (max (max H₁ H₂) (max H₃ (max H₄ H₅)))
  refine ⟨H₀, (hHd .ordinary).trans_le ((le_kindMax Hd _).trans (le_max_left _ _)),
    fun H β hH hβ => ?_⟩
  have k1 : H₁ ≤ H :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hH
  have k2 : H₂ ≤ H :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hH
  have k3 : H₃ ≤ H :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hH
  have k4 : H₄ ≤ H :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hH
  have k5 : H₅ ≤ H :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hH
  have hH1 : 1 < H := hH₁.trans_le k1
  intro N s
  choose b Y hb0 hpre0 hstep using fun g => hDens g H β
    (((le_kindMax Hd g).trans (le_max_left _ _)).trans hH) hβ
  have hpos : ∀ i, 0 < s.h i := fun i => by
    change 0 < stepH (d + 1) L H (N - i)
    have : 0 ≤ stiffGamma (d + 1) L := by
      unfold stiffGamma
      have hn' : (3 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
      exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
    unfold stepH; positivity
  -- the ordinary trajectory
  have stopped : HasStoppedDrift (d + 1) L N (T .ordinary).formal.α (T .ordinary).formal.ζ
      (b .ordinary) (Ed .ordinary) Dlog H := fun i hi hr => by
    refine ((hstep .ordinary i hi hr).2).trans (le_of_eq ?_)
    have h0 := (hpos i).ne'
    unfold StepScales.h at h0 ⊢
    unfold StepScales.δ stepDelta
    field_simp
    rfl
  have r0 := hExit H β k1 hβ (b .ordinary) (hb0 _) stopped
  have dist0 : ∀ i ≤ N, |b .ordinary i - s.h i| ≤ C₄ * (1 + Real.log (s.h i / H)) := fun i hi => by
    obtain ⟨B, hB⟩ := (hGrid H β k4 hβ).1 i hi
    exact hDist H β k3 hβ i hi B _ hB (hCompare H β k2 hβ _ (hb0 _) stopped r0 i hi B hB).2
  have run : ∀ g, ∀ i ≤ N, s.InRange i (b g i) ∧ |b g i - b .ordinary i| ≤ C₂ := fun g => by
    have hE : ∀ g i, Ed g * s.h i * s.δ i ≤ kindMax Ed * s.h i * s.δ i := fun g i => by
      have h1 := (hpos i).le
      have h2 : 0 ≤ s.δ i := by
        change 0 ≤ stepDelta (d + 1) L H Dlog (N - i)
        have h3 : H ≤ stepH (d + 1) L H (N - i) := by
          have : 0 ≤ stiffGamma (d + 1) L := by
            unfold stiffGamma
            have hn' : (3 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hn
            have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
            exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
          unfold stepH
          have := mul_nonneg this (Nat.cast_nonneg (α := ℝ) (N - i))
          linarith
        have h4 : 0 ≤ Real.log (stepH (d + 1) L H (N - i)) := Real.log_nonneg (hH1.le.trans h3)
        have h5 : 0 < stepH (d + 1) L H (N - i) := by linarith
        unfold stepDelta
        positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_kindMax Ed g) h1) h2
    refine hStr H k5 N (b .ordinary) (b g) (T .ordinary).formal.α (T .ordinary).formal.ζ
      (T g).formal.α (T g).formal.ζ ((hb0 g).trans (hb0 _).symm)
      (fun i hi => ⟨r0 i hi, dist0 i hi⟩) (fun i _ => ⟨?_, (fam g .ordinary).2.2 i⟩)
      (fun i hi => ((hstep .ordinary i hi fun j hj => r0 j (hj.trans hi.le)).2).trans
        (hE .ordinary i))
      fun i hi hr => ((hstep g i hi hr).2).trans (hE g i)
    have := ((fam .ordinary .ordinary).1 i).2.2
    linarith [abs_nonneg ((T .ordinary).formal.α i)]
  have pre : ∀ g, ∀ j ≤ N, ((T g).rules 𝒞).HasPrefix s Cm β (b g) (Y g) j := fun g j hj => by
    refine hasPrefix_mono (hCmd g) ?_
    cases j with
    | zero => exact hpre0 g
    | succ j => exact (hstep g j hj fun i hi => (run g i (by omega)).1).1
  have mir := hMir (d + 1) hn φ hφ 𝒞 hval L hL2 hev (T .plus) (T .minus) (hT _) (hT _) _ U
    (fun i => ⟨hcoef _ i, hcoef _ i⟩) s Cm β (b .plus) (b .minus) (Y .plus) (Y .minus) rfl hH1
    (hb0 _) (hb0 _) (fun i hi => ⟨(run _ i hi).1, (run _ i hi).1⟩)
    fun j hj => ⟨pre _ j hj, pre _ j hj⟩
  exact ⟨b, Y, fun g => ⟨hb0 g, pre g⟩, fun i hi => ⟨fun g => (run g i hi).1, (mir i hi).1,
    (mir i hi).2, fun g => (run g i hi).2.trans hCm2⟩⟩

end SigmaModel
