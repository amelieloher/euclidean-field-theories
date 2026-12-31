module

public import SigmaModel.Statements.Obs.Density
public import SigmaModel.Statements.Obs.Scales
public import SigmaModel.Statements.Step.Poly
public import SigmaModel.Statements.Step.RestoreAssembly
public import SigmaModel.Statements.Step.Step

/-!
# t.step from l.step.restore (paper, L2149-L2175)

`regularDensities` proves `Step` from `Restore`, `InitialDensity` and `StepErrors`. The strengths
and the bulk data are explicit recursions (`FormalTower.run`), so they do not depend on the length
of a prefix.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-! ### The class at a smaller exponent -/

section Exponent

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]

theorem Periods.JetLe.nonneg [Nonempty (Sph n)] {T : Periods G} {r : ℕ} {u : ℝ} {o : G}
    {X : Finset (EdgeOf G)} {f : Config G n → 𝕜} {N : ℝ} (h : T.JetLe r u o X f N) (hu : 0 < u) :
    0 ≤ N := by
  obtain ⟨a, h1, h2⟩ := h
  refine le_trans (Finset.sum_nonneg fun m hm => ?_) h1
  have hm : m ≤ r := by simpa [Nat.lt_succ_iff] using hm
  have p : Sph n := Classical.arbitrary _
  refine (norm_nonneg _).trans (h2 m hm (fun _ => p) (fun e _ => ?_) (fun _ _ => 0) fun j x v => ?_)
  · simpa [Periods.diff] using by positivity
  · simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity

theorem TermFamily.IsRegular.mono_exp [Nonempty (Sph n)] {F : TermFamily 𝕜 n G} {T : Periods G}
    {r M : ℕ} {u s s' δ : ℝ} (h : F.IsRegular T r M u s δ) (hu : 0 < u) (hs : s' ≤ s) :
    F.IsRegular T r M u s' δ where
  scale_pos := h.scale_pos
  supp := h.supp
  isLocal := h.isLocal
  invariant := h.invariant
  smooth := h.smooth
  bound := by
    obtain ⟨N, h1, h2⟩ := h.bound
    refine ⟨N, h1, fun o S => (Finset.sum_le_sum fun p _ => ?_).trans (h2 o S)⟩
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))) ((h1 o p.1 p.2).nonneg hu)

theorem WeightFamily.IsRegular.mono_exp [Nonempty (Sph n)] {K : WeightFamily 𝕜 n G} {T : Periods G}
    {M : ℕ} {u s s' κ : ℝ} (h : K.IsRegular T M u s κ) (hs : s' ≤ s) :
    K.IsRegular T M u s' κ where
  scale_pos := h.scale_pos
  measurable := h.measurable
  isLocal := h.isLocal
  active := h.active
  invariant := h.invariant
  bound := by
    obtain ⟨N, h1, h2⟩ := h.bound
    refine ⟨N, h1, fun x S hS => (Finset.sum_le_sum fun p _ => ?_).trans (h2 x S hS)⟩
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)))
      ((norm_nonneg _).trans (h1 p.1 p.2 fun _ => Classical.arbitrary _))

theorem BulkPart.IsRegular.mono_exp [Nonempty (Sph n)] {D : BulkPart 𝕜 n}
    {sym : Finset (Bool × Bool × Bool)} {r M : ℕ} {u s s' δ κ : ℝ} (h : D.IsRegular sym r M u s δ κ)
    (hu : 0 < u) (hs : s' ≤ s) : D.IsRegular sym r M u s' δ κ where
  smooth := h.smooth.mono_exp hu hs
  cover := h.cover.mono_exp hs
  translate := h.translate
  square := h.square
  affine := h.affine

end Exponent

/-! ### The data of the steps of a tower -/

theorem StepClass.IsValid.radius_pos {𝒞 : StepClass} (h : 𝒞.IsValid) : 0 < 𝒞.R := by
  have h1 : 0 < 𝒞.c * 𝒞.R := lt_of_lt_of_le (by positivity) h.radius
  exact (mul_pos_iff_of_pos_left h.c_pos).1 h1

/-- The rows of a root are summable. -/
theorem EdgeCoef.IsRoot.summable {ε : EdgeCoef} {κ : Lattice → ℝ} {c₀ c B : ℝ}
    (h : ε.IsRoot κ c₀ c B) (hc : 0 < c) (μ : Fin 2) :
    Summable fun p : Site 0 0 × Fin 2 => |ε (toLattice p.1) μ p.2| := by
  classical
  refine summable_of_sum_le (c := B) (fun _ => abs_nonneg _) fun S => ?_
  let S' : Finset Lattice := (S.image Prod.fst).image toLattice
  refine le_trans ?_ (h.bound S')
  calc ∑ p ∈ S, |ε (toLattice p.1) μ p.2|
      ≤ ∑ p ∈ S.image Prod.fst ×ˢ (Finset.univ : Finset (Fin 2)), |ε (toLattice p.1) μ p.2| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_product.2
          ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩) fun _ _ _ => abs_nonneg _
    _ = ∑ z ∈ S', ∑ ν, |ε z μ ν| := by
        rw [Finset.sum_product, Finset.sum_image fun _ _ _ _ h => toLattice_injective h]
    _ ≤ _ := Finset.sum_le_sum fun z _ => by
        have h0 : 0 ≤ ∑ μ, ∑ ν, |ε z μ ν| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h1 : ∑ ν, |ε z μ ν| ≤ ∑ μ, ∑ ν, |ε z μ ν| :=
          Finset.single_le_sum (f := fun μ => ∑ ν, |ε z μ ν|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
        have h2 : 1 ≤ Real.exp (c * euclNorm z) :=
          Real.one_le_exp (mul_nonneg hc.le (Real.sqrt_nonneg _))
        simpa using h1.trans (le_mul_of_one_le_left h0 h2)

namespace FormalTower

variable {𝒯 : FormalTower} {𝒞 : StepClass} {κ : ℕ → Lattice → ℝ}
  {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef} {n : ℕ} {s : StepScales n}

theorem IsRegular.sym_eq (h : 𝒯.IsRegular 𝒞 κ C ε) :
    𝒯.sym = Finset.univ ∨ 𝒯.sym = turnCodes :=
  (h.adapted 0).symm.elim .inr fun h => .inl h.1

theorem IsRegular.sym_nonempty (h : 𝒯.IsRegular 𝒞 κ C ε) : 𝒯.sym.Nonempty := by
  rcases h.sym_eq with h | h <;> rw [h]
  · exact Finset.univ_nonempty
  · exact ⟨(false, false, false), by simp [turnCodes]⟩

/-- The step at level `i` is a regular step with `N - i` observations left. -/
theorem IsRegular.isRegular_stepData (h : 𝒯.IsRegular 𝒞 κ C ε) {σ : ℕ → ℕ → ℝ} {U W Kc b : ℝ}
    {i : ℕ} (hs : (𝒯.grid i).side = s.L ∨ (𝒯.grid i).side = 5 * s.L)
    (hU : CoefBound (𝒯.poly i) σ U) (hb : s.InRange i b) :
    (𝒯.stepData 𝒞.d 𝒞.R ε W Kc s i b).IsRegular 𝒞 n s.L σ U W Kc s.P s.H (s.N - i) where
  kernels := by
    refine ⟨ε, κ i, C i, ?_, (h.adapted i).regular, fun hsym => ?_⟩
    · change StepGeometry.ofRoots 𝒯.c₀ _ _ _ = _
      rw [h.c₀_eq]
    · rcases (h.adapted i).symm with h1 | ⟨-, h2, -, h3, h4, h5⟩
      · exact absurd (h1.symm.trans hsym) (by decide)
      · exact ⟨h2, h5, h3, h4⟩
  side := hs
  sym := h.sym_eq
  coef := hU
  strength := hb
  scaleM := ⟨rfl, congrArg (stepM n s.L s.H) (by omega)⟩
  scaleP := rfl
  scaleU := ⟨rfl, congrArg (stepU n s.L s.H s.P) (by omega)⟩
  scaleW := rfl
  scaleK := rfl

/-- The conditions of convergence hold at every level. -/
theorem IsRegular.guard (h : 𝒯.IsRegular 𝒞 κ C ε) {σ : ℕ → ℕ → ℝ} {U b u : ℝ} (i : ℕ)
    (hU : CoefBound (𝒯.poly i) σ U) (hb : 0 < b) (hu : 0 < u) :
    DensityGuard (𝒯.rules 𝒞.d 𝒞.R ε).geom i 𝒯.sym b u (𝒯.poly i) where
  strength := hb
  threshold := hu
  radius := (h.adapted 0).valid.radius_pos
  symmetry := h.sym_nonempty
  coef := ⟨σ, U, hU⟩
  rows μ := (h.adapted i).regular.root.summable (h.adapted 0).valid.c_pos μ

/-- **The strengths and the bulk data of the levels** (L2141-L2147): from `β` and the data `Y₀` of
level zero, by the restoration of the step at each level. The length of a prefix does not enter. -/
noncomputable def run (𝒯 : FormalTower) (d R : ℝ) (ε : ℕ → EdgeCoef) (W Kc : ℝ) (s : StepScales n)
    {e v : Amb n} (h : IsFrame e v) (β : ℝ) (Y₀ : BulkPart ℝ n) : ℕ → ℝ × BulkPart ℝ n
  | 0 => (β, Y₀)
  | i + 1 =>
    let q := run 𝒯 d R ε W Kc s h β Y₀ i
    let X := 𝒯.stepData d R ε W Kc s i q.1
    ((X.restoration q.2 h).strength, X.nextBulk q.2 h)

end FormalTower

/-! ### One step -/

/-- The conclusion of `Restore` for the step `X₀`. -/
def StepData.Restores (X₀ : StepData) (n m : ℕ) (Cs K : ℝ) : Prop :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (D : BulkPart ℝ n) (X : StepOn ℝ n G G')
    (r : ℕ) (δ κ w : ℝ), X.IsOver X₀ D r K δ κ w →
      |X₀.increment n| ≤ K ∧ ∀ (e v : Amb n) (h : IsFrame e v),
      let R := X₀.restoration D h
      let F' := R.smoothOn X.T' X.smoothOut
      let K' := R.coverOn X.T' X.smoothOut X.coverOut
      let R₀ := Cs / (X₀.g.side : ℝ) ^ 2 * δ + K * X₀.eps ^ 6 * X₀.big ^ m
      let κ' := K * X₀.eps ^ (1 / 4 : ℝ) * Real.exp (-√X₀.p)
      (X₀.nextBulk D h).IsRegular X₀.sym r X₀.M' X₀.u' 64 R₀ κ' ∧
        X₀.u' ^ 2 * |R.shift - X₀.increment n| ≤ R₀ ∧
        F'.IsRegular X.T' r X₀.M' X₀.u' 64 R₀ ∧ K'.IsRegular X.T' X₀.M' X₀.u' 64 κ' ∧
        (X₀.nextBulk D h).Agrees X.T' w F' K' ∧
        ∀ [Fintype G] [Fintype G'] (V : Config G' n),
          X₀.g.observe X.T X.T' X₀.b (X.T.densityForm X₀.S X₀.lvl X₀.sym X₀.b X₀.u X₀.poly D.vol
              X.F X.K) V =
            X.T'.densityForm X₀.S (X₀.lvl + 1) X₀.sym R.strength X₀.u' (X₀.formalOut n).poly
              (X₀.nextBulk D h).vol F' K' V

section OneStep

variable {𝒯 : FormalTower} {𝒞 : StepClass} {κ : ℕ → Lattice → ℝ}
  {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef} {s : StepScales 𝒯.n}

/-- **One step of t.step** (L2150-L2167): the bulk data, the increment, and the densities on all
tori. -/
theorem oneStep (hT : 𝒯.IsRegular 𝒞 κ C ε) {σ : ℕ → ℕ → ℝ} {U W Kc Cs K b : ℝ}
    {i m : ℕ} (hs : s.L ≤ (𝒯.grid i).side) (hL : 4 * Cs ≤ (s.L : ℝ) ^ 2)
    (hL0 : 1 ≤ s.L) (hU : CoefBound (𝒯.poly (i + 1)) σ U) {Y : BulkPart ℝ 𝒯.n}
    (hE : IsStepError 𝒯.n s.L s.H s.P s.D m K (s.N - i) b)
    (hR : (𝒯.stepData 𝒞.d 𝒞.R ε W Kc s i b).Restores 𝒯.n m Cs K) (hY : 0 < s.u i)
    (hYr : (𝒯.rules 𝒞.d 𝒞.R ε).BulkAt s i Y) {e v : Amb 𝒯.n} (hf : IsFrame e v) :
    let X := 𝒯.stepData 𝒞.d 𝒞.R ε W Kc s i b
    let b' := (X.restoration Y hf).strength
    let Y' := X.nextBulk Y hf
    (𝒯.rules 𝒞.d 𝒞.R ε).BulkAt s (i + 1) Y' ∧
      |b' - b - (𝒯.α i + 𝒯.ζ i / b)| ≤ 4 * (s.h i * s.δ i) ∧
      (s.h (i + 1) / 3 ≤ b' ∧ b' ≤ 3 * s.h (i + 1)) ∧
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G'] (T : Periods G)
        (T' : Periods G') (f : Config G 𝒯.n → ℝ) (w : ℝ), Periods.IsCoarse (𝒯.grid i) T T' →
        T'.Long (K * s.M (i + 1)) → T'.Long w →
        (∀ w, T.Long w → (𝒯.rules 𝒞.d 𝒞.R ε).DensityAt s i b Y T w f) →
          (𝒯.rules 𝒞.d 𝒞.R ε).DensityAt s (i + 1) b' Y' T' w
            ((𝒯.grid i).observe T T' b f) := by
  intro X b' Y'
  have : Nonempty (Sph 𝒯.n) := ⟨⟨e, by simpa using hf.norm_e⟩⟩
  have hk : s.N - i - 1 = s.N - (i + 1) := by omega
  obtain ⟨⟨hδ0, hδ1⟩, hratio, horder, hcover, ⟨hu', hshift⟩, hh, hcomp⟩ := hE
  rw [hk] at hratio horder hcover hu' hshift hh hcomp
  change 0 ≤ s.δ i at hδ0
  change s.δ i ≤ (b ^ 2)⁻¹ at hδ1
  change s.δ i ≤ 2 * s.δ (i + 1) at hratio
  change K * X.eps ^ 6 * X.big ^ m ≤ s.δ (i + 1) / 2 at horder
  change K * X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p) ≤ s.ω (i + 1) at hcover
  change 0 < X.u' at hu'
  change s.δ (i + 1) ≤ 4 * (s.h i * s.δ i) * X.u' ^ 2 at hshift
  change 0 < s.h (i + 1) at hh
  -- the error fits into the next bound
  have hR₀ : Cs / (X.g.side : ℝ) ^ 2 * s.δ i + K * X.eps ^ 6 * X.big ^ m ≤ s.δ (i + 1) := by
    have h1 : (s.L : ℝ) ≤ X.g.side := by exact_mod_cast hs
    have h0 : (0 : ℝ) < s.L := by exact_mod_cast hL0
    have h2 : Cs / (X.g.side : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (pow_pos (h0.trans_le h1) 2)]
      nlinarith [pow_le_pow_left₀ h0.le h1 2]
    nlinarith [mul_le_mul_of_nonneg_right h2 hδ0]
  have hadm : X.Admits 8 (s.δ i) (s.ω i) Y :=
    ⟨.inr rfl, BulkPart.IsRegular.mono_exp hYr hY (by norm_num), hδ1, le_rfl⟩
  -- the step on the plane
  obtain ⟨hinc, hP⟩ := hR Lattice Lattice Y (X.onPlane Y) 8 _ _ (K * X.M')
    (StepData.isOver_plane hadm le_rfl)
  obtain ⟨P1, P2, -⟩ := hP e v hf
  have hb' : |b' - b - (𝒯.α i + 𝒯.ζ i / b)| ≤ 4 * (s.h i * s.δ i) := by
    have e1 : b' - b - (𝒯.α i + 𝒯.ζ i / b) = (X.restoration Y hf).shift - X.increment 𝒯.n := by
      change b + (X.restoration Y hf).shift - b - X.increment 𝒯.n = _
      ring
    rw [e1]
    have h1 := (P2.trans hR₀).trans hshift
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos hu' 2)
  have hcmp := hcomp b' (by
    have h1 : |b' - b| ≤ |b' - b - (𝒯.α i + 𝒯.ζ i / b)| + |𝒯.α i + 𝒯.ζ i / b| := by
      simpa using abs_add_le (b' - b - (𝒯.α i + 𝒯.ζ i / b)) (𝒯.α i + 𝒯.ζ i / b)
    have h2 : |𝒯.α i + 𝒯.ζ i / b| ≤ K := hinc
    exact h1.trans (by rw [add_comm]; exact add_le_add h2 hb'))
  refine ⟨BulkPart.IsRegular.mono P1 hR₀ hcover, hb', hcmp, ?_⟩
  -- the step on a torus
  intro G G' _ _ _ _ T T' f w hc hl hw hd
  have hlaw := (hT.adapted i).regular.grid.lawful
  have hw' : T'.Long (max w (K * X.M')) := by
    rcases max_choice w (K * X.M') with h | h <;> rw [h]
    · exact hw
    · exact hl
  obtain ⟨F, Kf, h1, h2, h3, -, h5⟩ := hd _ ((hc.long_iff hlaw _).2 hw')
  have hO : (X.onTorus T T' F Kf).IsOver X Y 8 K (s.δ i) (s.ω i) (max w (K * X.M')) :=
    { data := rfl
      admits := hadm
      regular :=
        { coarse := hc
          long := hl
          order := le_rfl
          smooth := h1.mono_exp hY (by norm_num)
          cover := h2.mono_exp (by norm_num)
          small := ⟨hδ0, hδ1⟩
          small' := ⟨(Real.exp_pos _).le, le_rfl⟩ }
      long := hw'
      scale := le_max_right _ _
      agrees := h3 }
  obtain ⟨-, -, t1, t2, t3, t4⟩ := (hR G G' Y _ 8 _ _ _ hO).2 e v hf
  have hbpos : 0 < b' := (div_pos hh three_pos).trans_le hcmp.1
  refine ⟨_, _, t1.mono hR₀, t2.mono hcover, t3.mono (le_max_left _ _),
    hT.guard (i + 1) hU hbpos hu', fun q => ?_⟩
  rw [show f = _ from funext h5]
  exact t4 q

end OneStep

/-! ### The induction over the length -/

theorem stepU_pos {n L : ℕ} {H : ℝ} (hn : 2 ≤ n) (hL : 1 ≤ L) (hH : 1 < H) (P : ℝ) (k : ℕ) :
    0 < stepU n L H P k := by
  have hγ : 0 ≤ stiffGamma n L * (k : ℝ) := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
    have := Real.pi_pos
    unfold stiffGamma
    positivity
  have hs : 1 < stepH n L H k := by unfold stepH; linarith
  exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hs) _)
    (Real.sqrt_pos.2 (zero_lt_one.trans hs))

theorem TorusChain.gibbs_eq (X : TorusChain) {n : ℕ} (β : ℝ) :
    (X.gibbs β : Config (X.Grp 0) n → ℝ) =
      fun q => Real.exp (-∑ e : EdgeOf (X.Grp 0), β / 2 * ‖(X.per 0).diff q e‖ ^ 2) := by
  funext q
  unfold TorusChain.gibbs periodEnergy
  have hs : ∀ i : Fin 2, Bg.latticeStep i = unitStep i := fun i => by
    funext μ; fin_cases i <;> fin_cases μ <;> simp [Bg.latticeStep, unitStep]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun i _ => ?_)
  rw [hs, norm_sub_rev]
  rfl

/-- The lower half of the initial interval (u.s45.initial, L1096–L1103, L2142).
The long-bond estimate uses `β u² ≥ p²/2`, including at equality. The background inputs are
`Bg.SupportTour` and `Bg.TourCount`, as for `InitialDensity`. -/
def InitialDensityHalf.Stmt : Prop :=
  ∀ (n : ℕ) (S : StepGeometry), 3 ≤ n → 0 < S.dStar → S.dStar < S.c₀ / 16 → S.c₀ ≤ 1 → 0 < S.rStar →
    (∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0) →
      ∀ (L : ℕ) (P D : ℝ), 2 ≤ L → 1 ≤ P → ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ (H β : ℝ) (k : ℕ), H₀ ≤ H →
          stepH n L H k / 2 ≤ β → β < stepH n L H k →
        ∃ K : WeightFamily ℝ n Lattice, let Y : BulkPart ℝ n := ⟨0, 0, K⟩
          let M := stepM n L H k
          let u := stepU n L H P k
          let δ := stepDelta n L H D k
          let ω := stepW n L H P k
          Y.IsRegular Finset.univ 8 M u 64 δ ω ∧
          ∀ (sym : Finset (Bool × Bool × Bool)) (G : Type) [AddCommGroup G] [Fintype G]
              (T : Periods G) (w : ℝ),
            sym.Nonempty → 20 * M ≤ w → T.Long w → T.IsRegularDensity S 0 sym β 0 Y 8 M u 64 δ ω w
              fun q : Config G n => Real.exp (-∑ e : EdgeOf G, β / 2 * ‖T.diff q e‖ ^ 2)

/-- **t.step from l.step.restore**, the initial density and the scale inequalities. -/
theorem regularDensities (hR : Restore.At) (hI : InitialDensity.Stmt)
    (hHalf : InitialDensityHalf.Stmt) (hE : StepErrors.Stmt) :
    Step.Stmt := by
  intro n 𝒞 hn
  by_cases hCl : 𝒞.IsValid
  swap
  · exact ⟨0, 1001, 1, by norm_num, one_pos, fun L _ 𝒯 κ C ε σ U _ hT =>
      absurd (hT.adapted 0).valid hCl⟩
  obtain ⟨Cs, hCs, m, L₀, P₁, hR⟩ := hR n 𝒞 64 hn hCl (by norm_num)
  obtain ⟨P₂, Clog, hClog, hE⟩ := hE n m hn
  refine ⟨max (max L₀ 2) ⌈4 * Cs⌉₊, max 1001 (max P₁ P₂), Clog,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), hClog, fun L hL 𝒯 κ C ε σ U h𝒯 hT hs hU => ?_⟩
  subst h𝒯
  simp only [max_le_iff] at hL
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL.1.2
  have hLs : 4 * Cs ≤ (L : ℝ) ^ 2 := by
    have h1 : 4 * Cs ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL.2)
    nlinarith
  obtain ⟨W, -, hR⟩ := hR L hL.1.1 σ U
  obtain ⟨Kc, -, hR⟩ := hR W le_rfl
  obtain ⟨K, hK, hR⟩ := hR Kc le_rfl
  refine ⟨max 20 K, le_trans (by norm_num) (le_max_left _ _), fun C_L hC P D hP hD => ?_⟩
  simp only [max_le_iff] at hC hP
  obtain ⟨H₁, hR⟩ := hR P hP.2.1
  obtain ⟨H₂, hH₂, hE⟩ := hE L K P D hL.1.2 hK hP.2.2 hD
  let S := (𝒯.rules 𝒞.d 𝒞.R ε).geom
  have hroot : ∀ y μ ν, S.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - S.c₀) else 0 := by
    intro y μ ν
    change ε 0 (toLattice y) μ ν = _
    rw [hT.root, ← hT.c₀_eq]
    have : toLattice y = 0 ↔ y = 0 :=
      ⟨fun h => toLattice_injective (h.trans (by funext i; fin_cases i <;> rfl)), fun h => by
        rw [h]; funext i; fin_cases i <;> rfl⟩
    simp only [edgeScalar, this]
    rfl
  have hd : S.dStar < S.c₀ / 16 := hCl.d_lt.trans_eq (by rw [← hT.c₀_eq]; rfl)
  have hc : S.c₀ ≤ 1 := hT.c₀_eq.trans_le hCl.c₀_lt.le
  have hP1 : 1 ≤ P := le_trans (by norm_num) hP.1
  obtain ⟨H₃, hH₃, hI⟩ := hI 𝒯.n S hn hCl.d_pos hd hc hCl.radius_pos hroot L P D hL.1.2 hP1
  obtain ⟨H₄, _, hHalf⟩ := hHalf 𝒯.n S hn hCl.d_pos hd hc hCl.radius_pos hroot
    L P D hL.1.2 hP1
  refine ⟨max (max H₁ H₂) (max H₃ H₄), 4,
    hH₃.trans_le ((le_max_left _ _).trans (le_max_right _ _)), by norm_num,
    fun H β N hH hβ _ => ?_⟩
  simp only [max_le_iff] at hH
  intro s
  have hinit := if h : stepH 𝒯.n L H N ≤ β then hI H β N hH.2.1 h
    else hHalf H β N hH.2.2 hβ (lt_of_not_ge h)
  obtain ⟨Kw, hY₀, hdens⟩ := hinit
  have hf := isFrame_basis (n := 𝒯.n) (by omega)
  let run := 𝒯.run 𝒞.d 𝒞.R ε W Kc s hf β ⟨0, 0, Kw⟩
  refine ⟨fun i => (run i).1, fun i => (run i).2, rfl, rfl, fun j => ?_⟩
  induction j with
  | zero =>
    refine fun _ _ => ⟨⟨fun i hi => ?_, fun X hX i hi w hw => ?_⟩, fun i hi => by omega⟩
    · obtain rfl : i = 0 := by omega
      exact ⟨hY₀.smooth, hY₀.cover, hY₀.translate, fun g _ => hY₀.square g (Finset.mem_univ g),
        hY₀.affine⟩
    · obtain rfl : i = 0 := by omega
      have hw' : (X.per 0).Long (max w (20 * s.M 0)) := by
        rcases max_choice w (20 * (s.M 0 : ℝ)) with h | h <;> rw [h]
        · exact hw
        · exact (hX.long 0 le_rfl).mono (mul_le_mul_of_nonneg_right hC.1 (Nat.cast_nonneg _))
      have key := (hdens 𝒯.sym _ (X.per 0) _ hT.sym_nonempty (le_max_right _ _) hw').mono le_rfl
        le_rfl (le_max_left _ _)
      rw [← X.gibbs_eq] at key
      exact key
  | succ j ih =>
    intro hj hr
    obtain ⟨⟨hB, hA⟩, hinc⟩ := ih (by omega) fun i hi => hr i (by omega)
    have hb := hr j j.lt_succ_self
    have hX := hT.isRegular_stepData (W := W) (Kc := Kc) (hs j) (hU j) hb
    have hRes := hR H hH.1.1 (s.N - j) (by change 1 ≤ N - j; omega) _ hX
    have hRes' : (𝒯.stepData 𝒞.d 𝒞.R ε W Kc s j (run j).1).Restores 𝒯.n m Cs K := by
      intro G G' _ _ D X r δ κ w hO
      obtain ⟨a, h⟩ := hRes ℝ G G' D X r δ κ w hO
      refine ⟨a, fun e v hf => ?_⟩
      obtain ⟨r1, r2, r3, r4, r5, -, -, r6⟩ := h e v hf
      exact ⟨r1, r2, r3, r4, r5, fun V => (r6 V).trans (Periods.strengthForm_real ..)⟩
    have one := oneStep hT (s := s) (W := W) (Kc := Kc) (Cs := Cs) (K := K) (i := j)
      (show L ≤ _ by rcases hs j with h | h <;> omega) hLs
      (by change 1 ≤ L; omega) (hU (j + 1))
      (hE H hH.1.2 (N - j) _ (by omega) hb.1 hb.2)
      hRes' (stepU_pos (by omega) (show 1 ≤ L by omega)
        (hH₃.trans_le hH.2.1) P _) (hB j le_rfl) hf
    obtain ⟨o1, o2, o3, o4⟩ := one
    refine ⟨⟨fun i hi => ?_, fun X hX i hi w hw => ?_⟩, fun i hi => ?_⟩
    · rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact hB i (by omega)
      · exact o1
    · rcases Nat.lt_or_eq_of_le hi with h | rfl
      · exact hA X (hX.mono j.le_succ) i (by omega) w hw
      · exact o4 _ _ (X.per j) (X.per (j + 1)) _ w (hX.compatible j j.lt_succ_self)
          ((hX.long (j + 1) le_rfl).mono (mul_le_mul_of_nonneg_right hC.2 (Nat.cast_nonneg _)))
          hw fun w hw => hA X (hX.mono j.le_succ) j le_rfl w hw
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl
      · exact hinc i h
      · exact ⟨o2.trans_eq (mul_assoc _ _ _).symm, o3⟩

end SigmaModel

