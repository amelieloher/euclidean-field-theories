module

public import SigmaModel.Defs.Drift.Setup
public import SigmaModel.Statements.Drift.Ordinary
public import SigmaModel.Statements.Drift.RateAssembly
public import SigmaModel.Statements.Loc.Derivatives
public import SigmaModel.Statements.Step.Poly

/-! d.intro.obs, t.step, t.stiff and u.s67.exit (L327–364, L2141–2172, L2635–2678).
Assemble the ordinary-grid inputs to the regular observation estimates. -/

@[expose] public section

namespace SigmaModel

/-- d.intro.obs, t.step, t.stiff and u.s67.exit (L327–364, L2141–2172, L2635–2678).
`OrdinaryTower`, `FormalBox` and `DriftRate` supply the uniform formal data.
`OrdinaryRun`, `DriftNoExit`, `DriftGridComparison` and `DriftGridCalculus` give
the prefixes and strengths. The density identities inherit measurability and
integrability from the prefixes and their observation kernels. -/
def RegularSetupExists.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∃ (Ag : ℕ → ℝ) (F : FormClass) (c₀ c Cst : ℝ) (L₀ : ℕ), 0 < c₀ ∧ 0 < c ∧ 0 < Cst ∧ 8 ≤ L₀ ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∃ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ) (κ : ℕ → Lattice → ℝ)
      (C₀ : ℕ → Lattice → Lattice → ℝ) (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
      3 ≤ A ∧ LocRegularRules K φ L Ag A σpoly ∧
      ∃ P₀ : ℝ, 1000 ≤ P₀ ∧ ∀ P ≥ P₀, ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ D ≥ D₀,
        ∃ H₀ M₀ : ℝ, 2 ≤ H₀ ∧ 0 < M₀ ∧
        ∀ H ≥ H₀, ∀ β ≥ H, ∃ (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
          RegularSetup φ K ⟨L, H, P, D, gridTop n L H β⟩ Ag F c₀ c Cst A σpoly β M₀ b B Y κ C₀ O ε

private theorem CoefBound.mono' {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C C' : ℝ} (h : CoefBound a σ C)
    (hC : C ≤ C') : CoefBound a σ C' := fun p hp =>
  ⟨(h p hp).1, fun S => ((h p hp).2 S).trans hC⟩

private theorem isValid_mono {G : StepGeometry} {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {C C' : ℝ} (h : G.IsValid φ L C) (hC : C ≤ C') : G.IsValid φ L C' :=
  ⟨h.pos, h.symm, fun i μ S => (h.bound i μ S).trans hC, h.root, h.nonneg, h.square, h.base⟩

/-- A smaller rate gives a weaker class. -/
private theorem isForm_rate {F : FormClass} {κ : Lattice → ℝ} (h : IsForm F κ) {a : ℝ} (ha : 0 < a)
    (haF : a ≤ F.rate) : IsForm { F with rate := a, rate_pos := ha } κ where
  decay S := (Finset.sum_le_sum fun x _ => by
    have : 0 ≤ euclNorm x := Real.sqrt_nonneg _
    gcongr).trans (h.decay S)
  turn := h.turn
  elliptic := h.elliptic
  expand := h.expand

private theorem isRegularStep_rate {O : StepOps Lattice Lattice}
    {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {c₀ c B : ℝ} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (h : O.IsRegularStep g A F c₀ c B κ C ε ε') {a : ℝ} (ha : 0 < a) (haF : a ≤ F.rate) :
    O.IsRegularStep g A { F with rate := a, rate_pos := ha } c₀ c B κ C ε ε' where
  grid := h.grid
  form := isForm_rate h.form ha haF
  form' := isForm_rate h.form' ha haF
  cov := h.cov
  root := h.root
  root' := h.root'
  step := h.step
  exact := h.exact
  bounded := h.bounded
  covariant := h.covariant

private theorem isRoot_mono {ε : EdgeCoef} {κ : Lattice → ℝ} {c₀ c B c' B' : ℝ}
    (h : ε.IsRoot κ c₀ c B) (hc : c' ≤ c) (hB : B ≤ B') : ε.IsRoot κ c₀ c' B' where
  symm := h.symm
  form := h.form
  nonneg := h.nonneg
  bound S := (Finset.sum_le_sum fun x _ => by
    have : 0 ≤ euclNorm x := Real.sqrt_nonneg _
    gcongr).trans ((h.bound S).trans hB)
  turn := h.turn

/-- The setup exists, from the statements which already give Theorem B. -/
theorem regularSetup_assembly (hTower : OrdinaryTower.Stmt) (hBox : FormalBox.Stmt)
    (hRate : DriftRate.Stmt) (hRun : OrdinaryRun.Stmt) (hExit : DriftNoExit.Stmt)
    (hCompare : DriftGridComparison.Stmt) (hGrid : DriftGridCalculus.Stmt) :
    RegularSetupExists.Stmt := by
  intro n hn φ hφ
  obtain ⟨𝒞, B, L₁, tower⟩ := hTower n hn φ hφ
  obtain ⟨ℓ₀, box⟩ := polyBounds hBox 𝒞 n
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨L₂, hL₂, rate⟩ := hRate d (by omega) φ hφ 𝒞
  obtain ⟨L₃, run⟩ := hRun (d + 1) hn φ hφ 𝒞
  have hvalid : 𝒞.IsValid := by
    have : NeZero (2 ^ (L₁ + 1)) := ⟨by positivity⟩
    obtain ⟨𝒯, κ, C, ε, -, -, -, hT, -⟩ := tower (2 ^ (L₁ + 1))
      ((Nat.lt_succ_self L₁).le.trans (Nat.lt_two_pow_self).le) ⟨L₁ + 1, rfl⟩
    exact (hT.adapted 0).valid
  let a := min 𝒞.F.rate 𝒞.c
  have ha : 0 < a := lt_min 𝒞.F.rate_pos hvalid.c_pos
  let F : FormClass := { 𝒞.F with rate := a, rate_pos := ha }
  refine ⟨𝒞.A, F, 𝒞.c₀, 𝒞.c, 𝒞.B, max (max L₁ ℓ₀) (max L₂ L₃),
    (by linarith [hvalid.d_pos, hvalid.d_lt]), hvalid.c_pos, hvalid.B_pos,
    hL₂.trans ((le_max_left _ _).trans (le_max_right _ _)), fun L _ hL hdy => ?_⟩
  have h1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have h0 : ℓ₀ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have h2 : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have h3 : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have h8 : 8 ≤ L := hL₂.trans h2
  obtain ⟨𝒯, κ, C, ε, hTn, hg, hsym, hT, hval⟩ := tower L h1 hdy
  obtain ⟨σ, 𝒜, K, hσ, hK, box⟩ := box L
  have hside : ∀ i, (𝒯.grid i).side = L := fun i => by rw [hg]; rfl
  have box := box 𝒯 κ C ε hTn hT (fun i => by rw [hside i]; exact ⟨h0, le_rfl⟩)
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
  obtain ⟨Cs, run⟩ := run L h3 hdy 𝒯 κ C ε _ U hTn hg hsym hT hcoef
  let A := max (max 3 B) (max (max U 𝒞.B) Cs)
  have k3 : 3 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have kB : B ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have kU : U ≤ A := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have kC : 𝒞.B ≤ A := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have kR : Cs ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  let R := 𝒯.rules 𝒞.d 𝒞.R ε
  have hval' : R.geom.IsValid φ L A := isValid_mono hval kB
  have hcoef' : ∀ i, CoefBound (R.poly i) (fun j m => σ (j, m)) A :=
    fun i => CoefBound.mono' (hcoef i) kU
  have hreg : ∀ i, (𝒯.ops i).IsRegularStep (𝒯.grid i) 𝒞.A F 𝒞.c₀ 𝒞.c 𝒞.B
      (κ i) (C i) (ε i) (ε (i + 1)) := fun i => by
    exact isRegularStep_rate (hT.adapted i).regular ha (min_le_left _ _)
  have hc₀ : R.geom.c₀ ≤ 1 := by
    change 𝒯.c₀ ≤ 1; rw [hT.c₀_eq]; exact hvalid.c₀_lt.le
  have hgrid : (ordinaryGrid φ L).IsRegular 𝒞.A := by
    have := (hreg 0).grid; rwa [hg] at this
  refine ⟨R, A, fun j m => σ (j, m), κ, C, 𝒯.ops, ε, k3, ⟨hgrid, hg, hsym, hval', hc₀, hcoef'⟩, ?_⟩
  obtain ⟨P₀, run⟩ := run A kR
  refine ⟨max P₀ 1000, le_max_right _ _, fun P hP => ?_⟩
  obtain ⟨D₀, run⟩ := run P ((le_max_left _ _).trans hP)
  refine ⟨max D₀ 0, le_max_right _ _, fun D hD => ?_⟩
  obtain ⟨H₁, E, hH₁, hE, run⟩ := run D ((le_max_left _ _).trans hD)
  have hD0 : 0 ≤ D := (le_max_right _ _).trans hD
  obtain ⟨H₂, -, exit⟩ := hExit (d + 1) L hn (by omega) _ _ _ _ rate D E hD0 hE
  obtain ⟨H₃, M₀, -, hM₀, compare⟩ := hCompare (d + 1) L hn (by omega) _ _ _ _ rate D E hD0 hE
  obtain ⟨_, H₄, _, _, grid⟩ := hGrid (d + 1) L hn (by omega) D hD0
  refine ⟨max (max H₁ H₂) (max (max H₃ H₄) 2), M₀,
    (le_max_right _ _).trans (le_max_right _ _), hM₀, fun H hH β hβ => ?_⟩
  have j1 : H₁ ≤ H := ((le_max_left _ _).trans (le_max_left _ _)).trans hH
  have j2 : H₂ ≤ H := ((le_max_right _ _).trans (le_max_left _ _)).trans hH
  have j3 : H₃ ≤ H :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hH
  have j4 : H₄ ≤ H :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hH
  have j5 : 2 ≤ H := ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  obtain ⟨b, Y, hb, hvol, stopped, pre⟩ := run H β j1 hβ
  have ranges := exit H β j2 hβ b hb stopped
  have cmp := compare H β j3 hβ b hb stopped ranges
  have hex := (grid H β j4 hβ).1
  choose! B' hB' using hex
  let s : StepScales (d + 1) := ⟨L, H, P, D, gridTop (d + 1) L H β⟩
  have pre' : ∀ j ≤ s.N, R.HasPrefix s A β b Y j :=
    fun j hj => pre j hj fun i hi => ranges i (hi.le.trans hj)
  have hroot : ∀ i, EdgeCoef.IsRoot (fun z μ ν => R.geom.edge i (toPlane z) μ ν) (κ i) R.geom.c₀
      F.rate A := fun i => by
    have h := isRoot_mono (hreg i).root (min_le_right 𝒞.F.rate 𝒞.c) kC
    have e : (fun z μ ν => R.geom.edge i (toPlane z) μ ν) = ε i := by
      funext z μ ν
      change ε i (toLattice (toPlane z)) μ ν = ε i z μ ν
      congr 1
      funext i
      fin_cases i <;> rfl
    have ec : R.geom.c₀ = 𝒞.c₀ := hT.c₀_eq
    rw [e, ec]; exact h
  refine ⟨b, B', Y, {
    grid := hg
    symm := hsym
    valid := ⟨inferInstance, hval'⟩
    c₀_eq := hT.c₀_eq
    c₀_le := hc₀
    coeff := hcoef'
    p_large := (le_max_right _ _).trans hP
    h_large := j5
    top := rfl
    beta_ge := hβ
    base := hT.base
    strength_zero := hb
    poly_zero := 𝒯.poly_zero
    vol_zero := hvol
    «prefix» := pre'
    lawful := fun i _ => ⟨hside i, ?_⟩
    tower := hT.tower
    form := fun i => (hreg i).form
    root := hroot
    step := hreg
    strength := fun k hk => ⟨ranges k hk, hB' k hk, (cmp k hk _ (hB' k hk)).2⟩ }⟩
  change (𝒯.grid i).IsLawful
  rw [hg]
  exact ordinaryGrid_isLawful φ (by omega)

end SigmaModel
