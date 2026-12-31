module

public import SigmaModel.Statements.Drift.Ordinary
public import SigmaModel.Statements.Drift.RateAssembly
public import SigmaModel.Statements.Drift.Strength
public import SigmaModel.Statements.Step.Poly
public import SigmaModel.Statements.Obs.Assembly
public import SigmaModel.Statements.Main

/-!
# t.stiff and t.stiff/light, L346–364 and L2635–2678

The ordinary-grid tower, its stopped run, and the square-density bridge supply
the data shared by both forms of Theorem B.
-/

@[expose] public section

namespace SigmaModel

/-- Input expected from the named statements. At fixed observation data
and cutoffs, t.step supplies a stopped strength sequence. If it stays
inside the intervals, one may use the square-prefix bridge and the
finite-side estimate. The decay rate is chosen before the cutoffs. -/
def DriftAssemblyInput : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∃ L₀ : ℕ, 8 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∃ (α ζ : ℕ → ℝ) (ρ C_L c : ℝ) (G : StepGeometry) (a : ℕ → PolyCoef)
        (σ : ℕ → ℕ → ℝ),
        3 ≤ C_L ∧ 0 < c ∧ HasDriftRate n L α ζ C_L ρ ∧
        G.IsValid φ L C_L ∧ (∀ i, CoefBound (a i) σ C_L) ∧
        ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → ∃ D₀ : ℝ, 0 ≤ D₀ ∧
          ∀ D : ℝ, D₀ ≤ D → ∃ H₀ E A : ℝ, 0 ≤ E ∧ 0 ≤ A ∧
            ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
              let N := gridTop n L H β
              ∃ (b : ℕ → ℝ) (Y : ℕ → BulkData n), b 0 = β ∧
                HasStoppedDrift n L N α ζ b E D H ∧
                ((∀ j ≤ N, stepH n L H (N - j) / 2 ≤ b j ∧
                  b j ≤ 2 * stepH n L H (N - j)) →
                  (∀ j ≤ N, ∀ R : ℕ, IsPrefixSide n L C_L H N j R →
                    IsRegularPrefix φ L G a H P D β N b Y j R) ∧
                  ∀ j ≤ N, ∀ (w : ℕ) [NeZero w],
                    IsPrefixSide n L C_L H N j (L ^ j * w) →
                    ∀ (e v : Amb n) (h : IsFrame e v),
                      |stiffnessSum h φ L w β j b - b j| ≤
                        A * Real.exp (-(c * w / stepM n L H (N - j))))

private theorem CoefBound.mono {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C C' : ℝ} (h : CoefBound a σ C)
    (hC : C ≤ C') : CoefBound a σ C' := fun p hp =>
  ⟨(h p hp).1, fun S => ((h p hp).2 S).trans hC⟩

private theorem StepGeometry.IsValid.mono {G : StepGeometry} {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {C C' : ℝ} (h : G.IsValid φ L C) (hC : C ≤ C') : G.IsValid φ L C' :=
  ⟨h.pos, h.symm, fun i μ S => (h.bound i μ S).trans hC, h.root, h.nonneg, h.square, h.base⟩

private theorem HasDriftRate.mono {n L : ℕ} {α ζ : ℕ → ℝ} {C C' ρ : ℝ}
    (h : HasDriftRate n L α ζ C ρ) (hC : C ≤ C') : HasDriftRate n L α ζ C' ρ :=
  ⟨h.1.trans hC, h.2.1, h.2.2.1, fun i => (h.2.2.2 i).trans
    (mul_le_mul_of_nonneg_right hC (pow_nonneg h.2.1.le i))⟩

/-- t.stiff, L2638–2678. Assemble the input from the formal box, rate, stopped run and
the two square-density interfaces. -/
theorem driftAssemblyInput (hTower : OrdinaryTower.Stmt) (hBox : FormalBox.Stmt)
    (hRate : DriftRate.Stmt) (hRun : OrdinaryRun.Stmt) (hBridge : SquarePrefix.Stmt)
    (hClass : SquareDensityClass.Stmt) (hSide : DriftFiniteSide.Stmt) : DriftAssemblyInput := by
  intro n hn φ hφ
  obtain ⟨𝒞, B, L₁, tower⟩ := hTower n hn φ hφ
  obtain ⟨ℓ₀, box⟩ := polyBounds hBox 𝒞 n
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨L₂, hL₂, rate⟩ := hRate d (by omega) φ hφ 𝒞
  obtain ⟨L₃, run⟩ := hRun (d + 1) hn φ hφ 𝒞
  refine ⟨max (max L₁ ℓ₀) (max L₂ L₃), hL₂.trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun L _ hL hdy => ?_⟩
  have h1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have h0 : ℓ₀ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have h2 : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have h3 : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have h8 : 8 ≤ L := hL₂.trans h2
  obtain ⟨𝒯, κ, C, ε, hTn, hg, hsym, hT, hval⟩ := tower L h1 hdy
  obtain ⟨σ, 𝒜, K, hσ, hK, box⟩ := box L
  have hside : ∀ i, (𝒯.grid i).side = L := fun i => by rw [hg]; rfl
  have box := box 𝒯 κ C ε hTn hT (fun i => by rw [hside i]; exact ⟨h0, le_rfl⟩)
  -- one bound for the families
  let U := K + ∑ p ∈ polyOrders, 𝒜 p
  have hUA : ∀ p ∈ polyOrders, 𝒜 p ≤ U := fun p hp => by
    have := Finset.single_le_sum (fun q _ => (hσ q).2) hp
    simp only [U]; linarith
  have hUK : K ≤ U := le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => (hσ q).2)
  have hcoef : ∀ i, CoefBound (𝒯.poly i) (fun j m => σ (j, m)) U := fun i p hp =>
    ⟨(hσ p).1, fun S => ((box i).1 p hp S).trans (hUA p hp)⟩
  have hαζ : ∀ i, |𝒯.α i| + |𝒯.ζ i| ≤ U := fun i => by
    have := (box i).2
    have := abs_nonneg (𝒯.out i).d₂
    have := abs_nonneg (𝒯.out i).d₄
    linarith
  obtain ⟨Cr, ρ, rate⟩ := rate L h2 hdy
  have rate := rate 𝒯 κ C ε _ U hTn hg hsym hT hcoef hαζ
  obtain ⟨C₀, run⟩ := run L h3 hdy 𝒯 κ C ε _ U hTn hg hsym hT hcoef
  let C_L := max (max 3 B) (max (max U Cr) C₀)
  have k3 : 3 ≤ C_L := (le_max_left _ _).trans (le_max_left _ _)
  have kB : B ≤ C_L := (le_max_right _ _).trans (le_max_left _ _)
  have kU : U ≤ C_L := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have kC : Cr ≤ C_L := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have kR : C₀ ≤ C_L := (le_max_right _ _).trans (le_max_right _ _)
  let R := 𝒯.rules 𝒞.d 𝒞.R ε
  have hval' : R.geom.IsValid φ L C_L := hval.mono kB
  have hcoef' : ∀ i, CoefBound (R.poly i) (fun j m => σ (j, m)) C_L := fun i => (hcoef i).mono kU
  obtain ⟨c, hc, side⟩ := hSide (d + 1) hn φ hφ L h8 hdy R _ C_L k3 hg hsym hval' hcoef'
  obtain ⟨P₀, run⟩ := run C_L kR
  refine ⟨𝒯.α, 𝒯.ζ, ρ, C_L, c, R.geom, R.poly, _, k3, hc, rate.mono kC, hval', hcoef', max P₀ 0,
    fun P hP => ?_⟩
  obtain ⟨D₀, run⟩ := run P ((le_max_left _ _).trans hP)
  refine ⟨max D₀ 0, le_max_right _ _, fun D hD => ?_⟩
  obtain ⟨H₁, E, hH₁, hE, run⟩ := run D ((le_max_left _ _).trans hD)
  obtain ⟨H₂, A, _, hA, side⟩ :=
    side P D ((le_max_right _ _).trans hP) ((le_max_right _ _).trans hD)
  refine ⟨max H₁ H₂, E, A, hE, hA.le, fun H β hH hβ => ?_⟩
  obtain ⟨b, Y, hb, -, stopped, pre⟩ := run H β ((le_max_left _ _).trans hH) hβ
  refine ⟨b, fun i => (Y i).toBulkData, hb, stopped, fun ranges => ?_⟩
  have hH1 : 1 < H := hH₁.trans_le ((le_max_left _ _).trans hH)
  have hγ : 0 ≤ stiffGamma (d + 1) L := by
    unfold stiffGamma
    have hn' : (3 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
  have hstep : ∀ k, 1 < stepH (d + 1) L H k := fun k => by
    have : 0 ≤ stiffGamma (d + 1) L * k := mul_nonneg hγ (Nat.cast_nonneg k)
    unfold stepH; linarith
  have hM : ∀ k, 1 ≤ stepM (d + 1) L H k := fun k => by
    have := Real.log_pos (hstep k)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hu : ∀ k, 0 < stepU (d + 1) L H P k := fun k => by
    have h1 := Real.log_pos (hstep k)
    have h2 := (zero_lt_one.trans (hstep k))
    unfold stepU stepP; positivity
  have hbpos : ∀ j ≤ gridTop (d + 1) L H β, 0 < b j := fun j hj => by
    have h2 := (zero_lt_one.trans (hstep (gridTop (d + 1) L H β - j)))
    linarith [(ranges j hj).1]
  let s : StepScales (d + 1) := ⟨L, H, P, D, gridTop (d + 1) L H β⟩
  have pre' : ∀ j ≤ s.N, R.HasPrefix s C_L β b Y j :=
    fun j hj => pre j hj fun i hi => ranges i (hi.le.trans hj)
  constructor
  · intro j hj R' hR'
    obtain ⟨hpos, ⟨w, hw⟩, hlong⟩ := hR'
    have hLp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hwpos : 0 < w := Nat.pos_of_ne_zero fun h => by simp [hw, h] at hpos
    refine isRegularPrefix_of_density hClass hval' hcoef' hj ?_ ⟨w, hw⟩
      (fun i hi => hbpos i (hi.trans hj)) (fun i _ => hu _) (fun i hi => ?_) fun i hi w' _ hw' => ?_
    · have := hlong j le_rfl
      have hm : (1 : ℝ) ≤ stepM (d + 1) L H (gridTop (d + 1) L H β - j) := by exact_mod_cast hM _
      rw [le_div_iff₀ (by positivity)] at this
      have h4 : (3 : ℝ) * (L : ℝ) ^ j ≤ R' := by
        refine le_trans ?_ this
        gcongr
        nlinarith
      exact_mod_cast h4
    · have key : (Y i).IsRegular R.sym 8 _ _ 64 _ _ := (pre' j hj).1 i hi
      rw [show R.sym = Finset.univ from hsym] at key
      exact key
    · have key := hBridge (d + 1) hn φ hφ L h8 R hg s C_L β b Y i k3
        (hbpos 0 (Nat.zero_le _) |>.trans_eq hb) (fun k hk => hbpos k (hk.le.trans (hi.trans hj)))
        (fun k _ => hM _) (hi.trans hj) (pre' i (hi.trans hj)) w' ?_
      · unfold StepRules.DensityAt at key
        rw [show R.sym = Finset.univ from hsym] at key
        exact key
      · intro k hk
        have h5 := hlong k (hk.trans hi)
        refine h5.trans (le_of_eq ?_)
        rw [← hw', Nat.cast_mul, Nat.cast_pow, div_eq_iff (by positivity)]
        rw [show (L : ℝ) ^ i = L ^ (i - k) * L ^ k by rw [← pow_add, Nat.sub_add_cancel hk]]
        ring
  · intro j hj w _ hw e v h
    refine side H β ((le_max_right _ _).trans hH) hβ b Y pre' ranges j hj w (fun i hi => ?_) e v h
    have h5 := hw.2.2 i hi
    refine h5.trans (le_of_eq ?_)
    rw [Nat.cast_mul, Nat.cast_pow, div_eq_iff (by positivity)]
    rw [show (L : ℝ) ^ j = L ^ (j - i) * L ^ i by rw [← pow_add, Nat.sub_add_cancel hi]]
    ring

end SigmaModel
