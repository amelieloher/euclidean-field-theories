module

public import SigmaModel.Statements.Step.Restore
public import SigmaModel.Statements.Exp.Log
public import SigmaModel.Statements.Exp.Scales

/-!
# Assembly of l.step.restore (paper, L1990-L2137)

`restore`: l.step.restore follows from p.exp.log (`ExpLog`, `CoverChanges`), the comparison of low
orders (`RawError`, which contains the contraction), and the statements on the restoration maps.
This checks the order of the constants: the exponent `s₁` of the covers comes from `CoverChanges`,
before `L`; the constants of `RawError` and `RestoreBounds` before `L`; the powers before
`P_cut`; and
the smallness from `LargeStep`.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-! ### Elementary facts -/

section Facts

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- With a strength which is a real number, `strengthForm` is `densityForm`. -/
theorem Periods.strengthForm_ofReal [Fintype G] (T : Periods G) (S : StepGeometry) (i : ℕ)
    (sym : Finset (Bool × Bool × Bool)) (b u : ℝ) (a : PolyCoef) (vol : 𝕜) (F : TermFamily 𝕜 n G)
    (K : WeightFamily 𝕜 n G) (q : Config G n) :
    T.strengthForm S i sym (b : 𝕜) u a vol F K q = T.densityForm S i sym b u a vol F K q := by
  have h1 : ∀ x : ℝ, ((Real.exp x : ℝ) : 𝕜) = NormedSpace.exp (x : 𝕜) := fun x => by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.algebraMap_exp_comm x
  unfold Periods.strengthForm Periods.densityForm
  rw [h1, ← NormedSpace.exp_add]
  congr 2
  unfold Periods.polySum
  push_cast
  ring

/-- The same for real families. -/
theorem Periods.strengthForm_real [Fintype G] (T : Periods G) (S : StepGeometry) (i : ℕ)
    (sym : Finset (Bool × Bool × Bool)) (b u : ℝ) (a : PolyCoef) (vol : ℝ) (F : TermFamily ℝ n G)
    (K : WeightFamily ℝ n G) (q : Config G n) :
    T.strengthForm S i sym b u a vol F K q = T.densityForm S i sym b u a vol F K q :=
  T.strengthForm_ofReal S i sym b u a vol F K q

theorem Periods.image_plane {i : DecidableEq Lattice} (P : Finset Lattice) :
    P.image Periods.plane.proj = P := by
  ext x; simp [Periods.plane]

theorem Periods.imageEdge_plane {i : DecidableEq (EdgeOf Lattice)} (X : Finset (EdgeOf Lattice)) :
    X.image Periods.plane.projEdge = X := by
  ext x; simp [Periods.plane, Periods.projEdge]

/-- On the plane nothing is folded. -/
theorem Periods.foldTerms_plane (F : TermFamily 𝕜 n Lattice) :
    Periods.plane.foldTerms F = F := by
  classical
  funext Y P X V
  unfold Periods.foldTerms
  rw [tsum_eq_single ⟨(P, X), Periods.image_plane P, Periods.imageEdge_plane X⟩]
  · rfl
  · rintro ⟨⟨p, x⟩, h1, h2⟩ hne
    refine absurd (Subtype.ext (Prod.ext ?_ ?_)) hne
    · exact (Periods.image_plane p).symm.trans h1
    · exact (Periods.imageEdge_plane x).symm.trans h2

theorem StepOn.IsOver.mono {X : StepOn 𝕜 n G G'} {X₀ : StepData} {D : BulkPart 𝕜 n} {r : ℕ}
    {K K' δ κ w : ℝ} {disk : Bool} (h : X.IsOver X₀ D r K' δ κ w disk) (hK : K ≤ K') :
    X.IsOver X₀ D r K δ κ w disk :=
  ⟨h.data, h.admits, ⟨h.regular.coarse, h.regular.long.mono
    (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)), h.regular.order, h.regular.smooth,
    h.regular.cover, h.regular.small, h.regular.small'⟩, h.long,
    (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)).trans h.scale, h.agrees⟩

/-- An ordinary step also lies in the larger cover disk (L6976–L6982). -/
theorem StepOn.IsOver.widen {X : StepOn 𝕜 n G G'} {X₀ : StepData} {D : BulkPart 𝕜 n}
    {r : ℕ} {K δ κ w : ℝ} (h : X.IsOver X₀ D r K δ κ w) : X.IsOver X₀ D r K δ κ w true := by
  have hR := h.regular.widen
  have hcap := hR.small'.2
  rw [h.data] at hcap
  exact ⟨h.data, ⟨h.admits.order, h.admits.regular, h.admits.small, hcap⟩,
    hR, h.long, h.scale, h.agrees⟩

/-- The plane has no periods. -/
theorem Periods.plane_long (w : ℝ) : Periods.plane.Long w := fun _ hz hp => absurd hp hz

theorem Periods.plane_isCoarse (g : StepGrid) :
    Periods.IsCoarse g Periods.plane Periods.plane := by
  intro x
  constructor
  · intro h
    exact ⟨0, rfl, by simpa [Periods.plane] using h⟩
  · rintro ⟨Y, hY, rfl⟩
    have : Y = 0 := hY
    simp [this, Periods.plane]

/-- **The step of the plane is a step over its bulk input.** -/
theorem StepData.isOver_plane {X : StepData} {D : BulkPart 𝕜 n} {r : ℕ} {K δ κ w : ℝ}
    {disk : Bool} (h : X.Admits r δ κ D disk) (hw : K * X.M' ≤ w) :
    (X.onPlane D).IsOver X D r K δ κ w disk where
  data := rfl
  admits := h
  regular :=
    { coarse := Periods.plane_isCoarse _
      long := Periods.plane_long _
      order := by rcases h.order with h | h <;> omega
      smooth := h.regular.smooth
      cover := h.regular.cover
      small := by
        obtain ⟨N, -, hN⟩ := h.regular.smooth.bound
        exact ⟨by simpa using hN 0 ∅, h.small⟩
      small' := by
        obtain ⟨N, -, hN⟩ := h.regular.cover.bound
        exact ⟨by simpa using hN 0 ∅ (by simp), h.small'⟩ }
  long := Periods.plane_long _
  scale := hw
  agrees := fun P Z _ _ q => ⟨fun o _ => congrArg₂ (fun P Z => D.smooth o P Z q)
    (Periods.image_plane P) (Periods.imageEdge_plane Z), congrArg₂ (fun P Z => D.cover P Z q)
    (Periods.image_plane P) (Periods.imageEdge_plane Z)⟩

end Facts

/-! ### Combining statements on steps over a bulk input -/

/-- A statement on steps over a bulk input is monotone in the power and the constant. -/
def BulkMono {disk : Bool} (n : ℕ)
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
    ℕ → ℝ → ℕ → ℝ → ℝ → ℝ → StepData → BulkPart 𝕜 n → StepOn 𝕜 n G G' → Prop) : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (D : BulkPart 𝕜 n)
    (X : StepOn 𝕜 n G G') (X₀ : StepData) (r : ℕ) (δ κ w : ℝ) (m m' : ℕ) (K K' : ℝ), X₀.IsNormal →
    m ≤ m' → 1 ≤ K → K ≤ K' → X.IsOver X₀ D r K' δ κ w disk → Q m K r δ κ w X₀ D X →
      Q m' K' r δ κ w X₀ D X

section Combine

variable {n : ℕ} {Cl : StepClass} {disk : Bool}
  {Q Q' : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
    ℕ → ℝ → ℕ → ℝ → ℝ → ℝ → StepData → BulkPart 𝕜 n → StepOn 𝕜 n G G' → Prop}

theorem ForBulk.and (hn : 2 ≤ n) (h : ForBulk n Cl Q disk) (h' : ForBulk n Cl Q' disk)
    (hQ : BulkMono (disk := disk) n Q) (hQ' : BulkMono (disk := disk) n Q') :
    ForBulk (disk := disk) n Cl fun m K r δ κ w X₀ D X =>
      Q m K r δ κ w X₀ D X ∧ Q' m K r δ κ w X₀ D X := by
  have key : ∀ {R : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → ℝ → StepData → BulkPart 𝕜 n → StepOn 𝕜 n G G' → Prop},
      BulkMono (disk := disk) n R →
      IsMonotoneBound fun m K X₀ => ∀ (𝕜 : Type) [RCLike 𝕜] (G G' : Type) [AddCommGroup G]
        [AddCommGroup G'] (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G') (r : ℕ) (δ κ w : ℝ),
          X.IsOver X₀ D r K δ κ w disk → R m K r δ κ w X₀ D X :=
    fun hR m m' K K' X₀ hX hm hK hK' h 𝕜 _ G G' _ _ D X r δ κ w hO =>
      hR 𝕜 G G' D X X₀ r δ κ w m m' K K' hX hm hK hK' hO (h 𝕜 G G' D X r δ κ w (hO.mono hK'))
  exact (Uniformly.and hn h h' (key hQ) (key hQ')).mono hn fun m K X₀ _ _ h 𝕜 _ G G' _ _ D X
    r δ κ w hO => ⟨h.1 𝕜 G G' D X r δ κ w hO, h.2 𝕜 G G' D X r δ κ w hO⟩

theorem BulkMono.and (hQ : BulkMono (disk := disk) n Q)
    (hQ' : BulkMono (disk := disk) n Q') :
    BulkMono (disk := disk) n fun m K r δ κ w X₀ D X =>
      Q m K r δ κ w X₀ D X ∧ Q' m K r δ κ w X₀ D X :=
  fun 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' h1 h2 h3 h4 h5 h =>
    ⟨hQ 𝕜 G G' D X X₀ r δ κ w m m' K K' h1 h2 h3 h4 h5 h.1,
      hQ' 𝕜 G G' D X X₀ r δ κ w m m' K K' h1 h2 h3 h4 h5 h.2⟩

/-- A statement of Section 5 about all steps holds for the steps over a bulk input. -/
theorem ForDiskSteps.forBulk {R : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'], ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop} (hn : 2 ≤ n)
    (h : ForDiskSteps n Cl R) :
    ForBulk (disk := true) n Cl fun m K r δ κ _ _ _ X => R m K r δ κ X :=
  Uniformly.mono hn h fun _ _ _ _ _ h 𝕜 _ G G' _ _ _ X r δ κ _ hO =>
    h 𝕜 G G' X r δ κ hO.data hO.regular

/-- The disk estimate restricts to the ordinary cap with the same constants. -/
theorem ForBulk.forOrdinary (hn : 2 ≤ n) (h : ForBulk n Cl Q true) : ForBulk n Cl Q :=
  Uniformly.mono hn h fun _ _ _ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO =>
    h 𝕜 G G' D X r δ κ w hO.widen

/-- New constants for large `H`. -/
theorem ForBulk.step (hS : LargeStep.Stmt) (hn : 3 ≤ n) (h : ForBulk n Cl Q disk) (f f' : ℕ → ℕ)
    (F F' : ℕ → ℝ → ℝ) (hF' : ∀ m K, 1 ≤ K → K ≤ F' m K)
    (hQ : ∀ (𝕜 : Type) [RCLike 𝕜] (G G' : Type) [AddCommGroup G] [AddCommGroup G']
      (D : BulkPart 𝕜 n) (X : StepOn 𝕜 n G G') (X₀ : StepData) (r : ℕ)
      (δ κ w : ℝ) (m : ℕ) (K : ℝ),
      1 ≤ K → X₀.IsLarge (f m) (max 1 (F m K)) → X.IsOver X₀ D r (F' m K) δ κ w disk →
      Q m K r δ κ w X₀ D X →
      Q m K r δ κ w X₀ D (X₀.onPlane D) →
        Q' (f' m) (F' m K) r δ κ w X₀ D X) : ForBulk n Cl Q' disk := by
  refine Uniformly.step hS hn h f f' F F' (fun m K hK => hK.trans (hF' m K hK)) ?_
  intro m K X₀ hK hL h 𝕜 _ G G' _ _ D X r δ κ w hO
  have hO' := hO.mono (hF' m K hK)
  exact hQ 𝕜 G G' D X X₀ r δ κ w m K hK hL hO (h 𝕜 G G' D X r δ κ w hO')
    (h 𝕜 Lattice Lattice D _ r δ κ w (StepData.isOver_plane hO'.admits hO'.scale))

end Combine

/-! ### The inequalities -/

theorem TermFamily.NormLe.mono {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {F : TermFamily 𝕜 n G} {r M : ℕ} {u s δ δ' : ℝ} (h : F.NormLe T r M u s δ)
    (hδ : δ ≤ δ') : F.NormLe T r M u s δ' := by
  obtain ⟨N, h1, h2⟩ := h
  exact ⟨N, h1, fun o S => (h2 o S).trans hδ⟩

/-- `C g⁶ X_*^m` is monotone in the power and the constant. -/
theorem StepData.IsNormal.error_le {X : StepData} (h : X.IsNormal) {m m' : ℕ} {K K' : ℝ}
    (hm : m ≤ m') (hK : 0 ≤ K) (hK' : K ≤ K') {t : ℝ} (ht : 0 ≤ t) :
    K * t * X.big ^ m ≤ K' * t * X.big ^ m' :=
  mul_le_mul (mul_le_mul_of_nonneg_right hK' ht) (pow_le_pow_right₀ h.big hm)
    (pow_nonneg (zero_le_one.trans h.big) _) (mul_nonneg (hK.trans hK') ht)

theorem StepData.IsNormal.eps_pos {X : StepData} (h : X.IsNormal) : 0 < X.eps :=
  inv_pos.2 (Real.sqrt_pos.2 (zero_lt_one.trans_le h.strength))

theorem StepData.IsNormal.eps_le_one {X : StepData} (h : X.IsNormal) : X.eps ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h.strength)

theorem StepData.IsNormal.inv_sq_le {X : StepData} (h : X.IsNormal) : (X.b ^ 2)⁻¹ ≤ X.eps := by
  have h0 : 0 < √X.b := Real.sqrt_pos.2 (zero_lt_one.trans_le h.strength)
  refine inv_anti₀ h0 ?_
  calc √X.b ≤ √X.b ^ 4 := le_self_pow₀ (Real.one_le_sqrt.2 h.strength) (by norm_num)
    _ = X.b ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (zero_le_one.trans h.strength)]

/-- The changes and the cover are small against `(M')⁻²`. -/
theorem StepData.IsLarge.quarter {X : StepData} {m : ℕ} {t K : ℝ} (ht : 1 ≤ t) (hK : t ^ 4 ≤ K)
    (h : X.IsLarge (4 * m) K) : t * X.eps ^ (1 / 4 : ℝ) * X.big ^ m ≤ 1 := by
  have he := h.normal.eps_pos
  have hB : 0 ≤ X.big := zero_le_one.trans h.normal.big
  have hq : (X.eps ^ (1 / 4 : ℝ)) ^ 4 = X.eps := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]; norm_num
  refine (pow_le_one_iff_of_nonneg (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  calc (t * X.eps ^ (1 / 4 : ℝ) * X.big ^ m) ^ 4 = t ^ 4 * X.big ^ (4 * m) * X.eps := by
        rw [mul_pow, mul_pow, hq, ← pow_mul, mul_comm m 4]; ring
    _ ≤ K * X.big ^ (4 * m) * X.eps := by gcongr
    _ ≤ 1 := h.small

/-- A prescribed constant below the smallness multiplier is below the strength. -/
theorem StepData.IsLarge.le_strength {X : StepData} {m : ℕ} {A K : ℝ}
    (h : X.IsLarge m K) (hA : 0 ≤ A) (hAK : A ≤ K) : A ≤ X.b := by
  have he := h.normal.eps_pos
  have hb : 1 ≤ √X.b := Real.one_le_sqrt.2 h.normal.strength
  have hsmall : A * X.eps ≤ 1 := by
    refine le_trans ?_ h.small
    exact mul_le_mul_of_nonneg_right
      (hAK.trans (le_mul_of_one_le_right (hA.trans hAK) (one_le_pow₀ h.normal.big))) he.le
  have ha : A ≤ √X.b := by
    have hd : A / √X.b ≤ 1 := by
      simpa only [StepData.eps, div_eq_mul_inv] using hsmall
    simpa only [one_mul] using (div_le_iff₀ (zero_lt_one.trans_le hb)).1 hd
  exact ha.trans (by nlinarith [Real.sq_sqrt (zero_le_one.trans h.normal.strength)])

/-- The bounded formal increment may be used in the strength domain of `NominalTerms`. -/
theorem StepData.IsLarge.nominal_close {X : StepData} {m n : ℕ} {A K : ℝ}
    (h : X.IsLarge m K) (hinc : |X.increment n| ≤ A) (hAK : 4 * A ≤ K) :
    |X.increment n| ≤ X.b / 4 := by
  have hA := (abs_nonneg _).trans hinc
  have hb := h.le_strength (mul_nonneg (by norm_num) hA) hAK
  linarith

/-- The squared output threshold in units of the incoming strength (L2088, L2128). -/
theorem StepData.IsLarge.strength_mul_threshold_sq {X : StepData} {m : ℕ} {K : ℝ}
    (h : X.IsLarge m K) : 1 ≤ 4 * X.b * X.u' ^ 2 := by
  have he := h.normal.eps_pos
  have hr : 0 < √X.b := Real.sqrt_pos.2 (zero_lt_one.trans_le h.normal.strength)
  have hp : X.eps ≤ 2 * X.u' := by
    calc X.eps ≤ X.eps * X.p := le_mul_of_one_le_right he.le h.one_le_p
      _ ≤ 2 * X.u := h.window.1
      _ ≤ 2 * X.u' := mul_le_mul_of_nonneg_left h.ratioU.2.1 (by norm_num)
  have hpu : 1 ≤ 2 * X.u' * √X.b := by
    rwa [StepData.eps, inv_le_iff_one_le_mul₀ hr] at hp
  calc
    1 ≤ (2 * X.u' * √X.b) ^ 2 := by nlinarith
    _ = _ := by rw [mul_pow, Real.sq_sqrt (zero_le_one.trans h.normal.strength)]; ring

/-- **The mask changes enter the cover** (L2130-L2137): `CoverChanges` for the changes which are
listed by their supports. -/
theorem joinChanges {s s₁ C : ℝ} {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
    (h : ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G' I : Type) [AddCommGroup G'] [Countable I]
      (T' : Periods G') (u' : ℝ) (M' : ℕ) (K : WeightFamily 𝕜 n G') (κ ε : ℝ)
      (supp : I → Finset G')
      (D : I → Config G' n → 𝕜) (d : I → ℝ), 0 < u' → 1 ≤ M' → K.IsRegular T' M' u' s₁ κ →
      C * (M' : ℝ) ^ 2 * κ ≤ 1 → C * (M' : ℝ) ^ 2 * ε ≤ 1 → (∀ l, (supp l).Nonempty) →
      (∀ l, T'.Connected (supp l)) → (∀ l, Measurable (D l)) →
      (∀ l, DependsOn (D l) (supp l : Set G')) →
      (∀ l (h : Amb n ≃ₗᵢ[ℝ] Amb n) V, D l (rotConfig h V) = D l V) →
      (∀ l V, D l V ≠ 0 → ∃ f ∈ T'.bondsIn (supp l), u' < ‖T'.diff V f‖) →
      (∀ l V, ‖D l V‖ ≤ d l) → SiteLe T' M' s₁ supp d ε →
        (joinCover K supp D).IsRegular T' M' u' s (C * κ) ∧
        ∀ [Fintype G'] [Fintype I] (V : Config G' n),
          NormedSpace.exp (∑ l, D l V) * T'.coverSum K u' V = T'.coverSum (joinCover K supp D) u' V)
    (T : Periods G) {u : ℝ} {M : ℕ} {K : WeightFamily 𝕜 n G} {κ ε : ℝ}
    {A : Finset G → Config G n → 𝕜} (hu : 0 < u) (hM : 1 ≤ M) (hK : K.IsRegular T M u s₁ κ)
    (hκ : C * (M : ℝ) ^ 2 * κ ≤ 1) (hε : C * (M : ℝ) ^ 2 * ε ≤ 1)
    (hA : (∀ P, Measurable (A P)) ∧ (∀ P, DependsOn (A P) (P : Set G)) ∧
      (∀ P (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, A P (rotConfig g V) = A P V) ∧
      (∀ P V, A P V ≠ 0 → P.Nonempty ∧ T.Connected P ∧ ∃ f ∈ T.bondsIn P, u < ‖T.diff V f‖) ∧
      ∃ d : Finset G → ℝ, (∀ P V, ‖A P V‖ ≤ d P) ∧ SiteLe T M s₁ id d ε) :
    let K' := joinCover K (fun P : Restoration.ChangeKey T => P.1) fun P => A P.1
    K'.IsRegular T M u s (C * κ) ∧ ∀ [Fintype G] (V : Config G n),
      T.coverSum K' u V = T.coverSum K u V * NormedSpace.exp (∑ P, A P V) := by
  classical
  obtain ⟨a1, a2, a3, a4, d, a5, a6⟩ := hA
  have : Countable G :=
    Function.Surjective.countable (f := T.proj) fun x => ⟨T.lift x, T.proj_lift x⟩
  have key := h 𝕜 n G (Restoration.ChangeKey T) T u M K κ ε (fun P => P.1) (fun P => A P.1)
    (fun P => d P.1) hu hM hK hκ hε (fun P => P.2.1) (fun P => P.2.2) (fun P => a1 _)
    (fun P => a2 _) (fun P => a3 _) (fun P V hP => (a4 _ V hP).2.2) (fun P => a5 _) fun y Y hY => by
      have h1 := a6 y (Y.map (Function.Embedding.subtype _)) (by simpa using hY)
      simpa [Finset.sum_map] using h1
  refine ⟨key.1, fun {_} V => ?_⟩
  have : Fintype (Restoration.ChangeKey T) := Fintype.ofFinite _
  rw [← key.2 V, mul_comm]
  congr 2
  rw [← Finset.sum_subtype (Finset.univ.filter fun P : Finset G => P.Nonempty ∧ T.Connected P)
    (by simp) fun P => A P V]
  exact Finset.sum_filter_of_ne fun P _ hP => ⟨(a4 P V hP).1, (a4 P V hP).2.1⟩

/-- Bulk extraction uses only the raw jets, the affine shift bound and the scale
inequalities. It precedes the counterterm fold and the exponent identity (L2116–L2128). -/
theorem bulkExtraction (htests : RawBulkTests.Stmt) {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (R : Restoration 𝕜 n) {r : ℕ} {s N C R₀ K : ℝ} {inc : 𝕜}
    (hr : 2 ≤ r) (hu : 0 < R.u) (hs : 0 ≤ s) (hraw : R.raw.IsRegular Periods.plane r R.M R.u s N)
    (hb0 : 0 ≤ R.b) (hb : 8 * K ≤ R.b) (hbu : 1 ≤ 4 * R.b * R.u ^ 2)
    (hsmall : 32 * C * R₀ ≤ 1) (hinc : ‖inc‖ ≤ K)
    (hshift : R.u ^ 2 * ‖R.shift - inc‖ ≤ C * R₀) :
    R.RawTestsSummable ∧ ‖R.strength - (R.b : 𝕜)‖ ≤ R.b / 4 := by
  refine ⟨htests 𝕜 n R r s N hr hu hs hraw, ?_⟩
  let d := ‖R.shift - inc‖
  have hmul := mul_le_mul_of_nonneg_right hbu (norm_nonneg (R.shift - inc))
  have hd : d ≤ R.b / 8 := calc
    d ≤ (4 * R.b * R.u ^ 2) * d := by simpa using hmul
    _ = (4 * R.b) * (R.u ^ 2 * d) := by ring
    _ ≤ (4 * R.b) * (C * R₀) := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ = (R.b / 8) * (32 * C * R₀) := by ring
    _ ≤ R.b / 8 := by simpa using mul_le_mul_of_nonneg_left hsmall (by positivity)
  have h := norm_add_le (R.shift - inc) inc
  rw [sub_add_cancel] at h
  change ‖(R.b : 𝕜) + R.shift - (R.b : 𝕜)‖ ≤ R.b / 4
  rw [add_comm, add_sub_cancel_right]
  change ‖R.shift - inc‖ ≤ R.b / 8 at hd
  linarith

/-! ### l.step.restore -/

/-- **l.step.restore from its parts.** -/
theorem restoreDisk (h1 : ExpLogDisk.Stmt) (h2 : CoverChanges.Stmt) (h3 : RawError.Stmt)
    (h4 : RestoreBounds.Stmt) (h5 : RestoreStructure.Stmt) (h6 : RestoreExponent.Stmt)
    (h7 : ChangeBounds.Stmt) (htests : RawBulkTests.Stmt) (hS : LargeStep.Stmt) :
    Restore.At true := by
  intro n Cl s hn hCl hs
  have hn2 : 2 ≤ n := by omega
  obtain ⟨s₁, Cc, hs₁, hCc, cover⟩ := h2 s hs
  obtain ⟨Cs, hCs, raw⟩ := h3 n Cl s hn hCl hs
  obtain ⟨C₁, hC₁, bounds⟩ := h4 n Cl s hn hCl hs
  have hs₁0 : 0 ≤ s₁ := hs.trans hs₁
  -- the part of p.exp.log which is used
  have exp : ForBulk (disk := true) n Cl fun {𝕜} _ {G G'} _ _ _ _ r _ _ _ _ _ X =>
      X.smoothOut.IsRegular X.T' r X.M' X.u' s₁ (X.eps ^ (1 / 4 : ℝ)) ∧
      X.coverOut.IsRegular X.T' X.M' X.u' s₁ (X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p)) ∧
      ∀ [Fintype G] [Fintype G'] (vol : 𝕜) (V : Config G' n),
        X.g.observe X.T X.T' X.b
            (X.T.densityForm X.S X.lvl X.sym X.b X.u X.poly vol X.F X.K) V =
          X.T'.densityForm X.S (X.lvl + 1) X.sym X.b X.u' 0 (X.volOut n vol) X.smoothOut
            X.coverOut V :=
    Uniformly.mono hn2 (ForDiskSteps.forBulk hn2 (h1 n Cl s₁ hn hCl hs₁0))
      fun _ _ _ _ _ h 𝕜 _ G G' _ _ D X r δ κ w hO =>
        let H := h 𝕜 G G' D X r δ κ w hO
        ⟨H.1, H.2.2.2.1, H.2.2.2.2⟩
  have mraw : BulkMono (disk := true) n fun {𝕜} _ {_ _} _ _ m K r δ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
        let N := (X₀.restoration D h).nominal ((X₀.drop n : ℝ) : 𝕜) ((X₀.increment n : ℝ) : 𝕜)
        ((X.smoothOut - X.T'.foldTerms N).gather X.T' X₀.M').NormLe X.T' r X₀.M' X₀.u' s
          (Cs / (X₀.g.side : ℝ) ^ 2 * δ + K * X₀.eps ^ 6 * X₀.big ^ m) :=
    fun _ _ _ _ _ _ _ _ X₀ _ _ _ _ m m' K K' hX hm hK hK' _ h e v hf => (h e v hf).mono
      (add_le_add le_rfl (hX.error_le hm (zero_le_one.trans hK) hK' (pow_nonneg hX.eps_pos.le _)))
  have mchange : BulkMono (disk := true) n fun {_} _ {_ G'} _ _ m K _ _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
        let A := (X₀.restoration D h).changeOn X.T' X.smoothOut
        (∀ P, Measurable (A P)) ∧ (∀ P, DependsOn (A P) (P : Set G')) ∧
          (∀ P (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, A P (rotConfig g V) = A P V) ∧
          (∀ P V, A P V ≠ 0 → P.Nonempty ∧ X.T'.Connected P ∧
            ∃ f ∈ X.T'.bondsIn P, X₀.u' < ‖X.T'.diff V f‖) ∧
          ∃ d : Finset G' → ℝ, (∀ P V, ‖A P V‖ ≤ d P) ∧
            SiteLe X.T' X₀.M' s₁ id d (K * X₀.eps ^ (1 / 4 : ℝ) * X₀.big ^ m) := by
    intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hK' _ h e v hf
    obtain ⟨a1, a2, a3, a4, d, a5, a6⟩ := h e v hf
    exact ⟨a1, a2, a3, a4, d, a5, fun y Y hY => (a6 y Y hY).trans
      (hX.error_le hm (zero_le_one.trans hK) hK' (Real.rpow_nonneg hX.eps_pos.le _))⟩
  have mbounds : BulkMono (disk := true) n fun {𝕜} _ {_ _} _ _ _ K r _ _ _ X₀ D X =>
      |X₀.increment n| ≤ K ∧ ∀ (e v : Amb n) (h : IsFrame e v) (R₀ : ℝ), 0 ≤ R₀ → R₀ ≤ 1 →
        let R := X₀.restoration D h
        let N := R.nominal ((X₀.drop n : ℝ) : 𝕜) ((X₀.increment n : ℝ) : 𝕜)
        ((R.raw - N).gather Periods.plane X₀.M').NormLe Periods.plane r X₀.M' X₀.u' s R₀ →
        (X₀.u' ^ 2 * ‖R.shift - ((X₀.increment n : ℝ) : 𝕜)‖ ≤ C₁ * R₀) ∧
        (R.RawTestsSummable → ‖R.strength - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
          ((X.smoothOut - X.T'.foldTerms N).gather X.T' X₀.M').NormLe
            X.T' r X₀.M' X₀.u' s R₀ →
              (R.smoothOn X.T' X.smoothOut).NormLe X.T' r X₀.M' X₀.u' s (C₁ * R₀)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK' _ h => ⟨h.1.trans hK', h.2⟩
  have m5 := (h6 n Cl hn hCl).and hn2 (h7 n Cl s₁ hn hCl hs₁0)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange
  have m4 := (h5 n Cl hn hCl).and hn2 m5
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange)
  have m3 := bounds.and hn2 m4 mbounds
    (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange))
  have m2 := raw.and hn2 m3 mraw
    (mbounds.and (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange)))
  have all := exp.and hn2 m2 (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
    (mraw.and (mbounds.and (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (.and (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) mchange))))
  refine ⟨C₁ * Cs, by positivity, all.step hS hn (fun m => 4 * (m + 2)) id
        (fun _ K => (Cc * K) ^ 4 + 32 * C₁ * (Cs + K) + 8 * K)
    (fun _ K => C₁ * K + K + Cc) ?_ ?_⟩
  · intro _ K hK
    nlinarith [mul_nonneg (zero_le_one.trans hC₁) (zero_le_one.trans hK)]
  intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m K hK hL hO hX hP
  refine ⟨hX.2.2.1.1.trans (by
    nlinarith [mul_nonneg (zero_le_one.trans hC₁) (zero_le_one.trans hK)]), ?_⟩
  intro e v hf
  obtain rfl := hO.data
  have hN := hL.normal
  have he := hN.eps_pos
  have hB : 0 ≤ X.big := zero_le_one.trans hN.big
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hCK : 1 ≤ Cc * K := one_le_mul_of_one_le_of_one_le hCc hK
  have hM' : 1 ≤ X.M' := by exact_mod_cast (le_max_left _ _).trans hL.range.2
  have hu' : 0 < X.u' := hL.ratioU.1.trans_le hL.ratioU.2.1
  have hMB : (X.M' : ℝ) ≤ X.big := by
    have h1 : (X.M' : ℝ) ≤ X.M := by exact_mod_cast hL.ratioM.1
    unfold StepData.big; linarith [hL.one_le_p]
  -- the error `R₁`
  set R₁ := Cs / (X.g.side : ℝ) ^ 2 * δ + K * X.eps ^ 6 * X.big ^ m with hR₁
  have hδ := hO.regular.small
  have hR0 : 0 ≤ R₁ := by have := hδ.1; positivity
  have hRmajor : R₁ ≤ (Cs + K) * X.big ^ (4 * (m + 2)) * X.eps := by
    have h1 : Cs / (X.g.side : ℝ) ^ 2 * δ ≤ Cs * X.eps := by
      refine mul_le_mul ?_ (hδ.2.trans hN.inv_sq_le) hδ.1 hCs.le
      rcases Nat.eq_zero_or_pos X.g.side with h0 | h0
      · simp [h0, hCs.le]
      · exact div_le_self hCs.le (one_le_pow₀ (by exact_mod_cast h0))
    have hp : X.big ^ m ≤ X.big ^ (4 * (m + 2)) := pow_le_pow_right₀ hN.big (by omega)
    have h2 : K * X.eps ^ 6 * X.big ^ m ≤ K * X.big ^ (4 * (m + 2)) * X.eps := by
      calc K * X.eps ^ 6 * X.big ^ m ≤ K * X.eps * X.big ^ (4 * (m + 2)) := by
            gcongr
            exact pow_le_of_le_one he.le hN.eps_le_one (by norm_num)
        _ = _ := by ring
    have h3 : Cs * X.eps ≤ Cs * X.big ^ (4 * (m + 2)) * X.eps := by
      gcongr
      exact le_mul_of_one_le_right hCs.le (one_le_pow₀ hN.big)
    linarith
  have hRsmall : 32 * C₁ * R₁ ≤ 1 := by
    calc
      _ ≤ (32 * C₁ * (Cs + K)) * X.big ^ (4 * (m + 2)) * X.eps := by
        rw [show 32 * C₁ * (Cs + K) * X.big ^ (4 * (m + 2)) * X.eps =
            (32 * C₁) * ((Cs + K) * X.big ^ (4 * (m + 2)) * X.eps) by ring]
        exact mul_le_mul_of_nonneg_left hRmajor (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((show 32 * C₁ * (Cs + K) ≤
          (Cc * K) ^ 4 + 32 * C₁ * (Cs + K) + 8 * K by
            have ha : 0 ≤ (Cc * K) ^ 4 := by positivity
            linarith).trans (le_max_right _ _)) (by positivity)) he.le).trans hL.small
  have hR1 : R₁ ≤ 1 := by
    have hc : 1 ≤ 32 * C₁ := by linarith
    exact (le_mul_of_one_le_left hR0 hc).trans hRsmall
  have hle : C₁ * R₁ ≤ C₁ * Cs / (X.g.side : ℝ) ^ 2 * δ +
      (C₁ * K + K + Cc) * X.eps ^ 6 * X.big ^ m := by
    have : 0 ≤ (K + Cc) * X.eps ^ 6 * X.big ^ m := by positivity
    rw [hR₁]
    calc _ = C₁ * Cs / (X.g.side : ℝ) ^ 2 * δ + C₁ * K * X.eps ^ 6 * X.big ^ m := by ring
      _ ≤ _ := by linarith
  -- the changes and the cover
  have hq : Cc * K * X.eps ^ (1 / 4 : ℝ) * X.big ^ (m + 2) ≤ 1 := by
    refine StepData.IsLarge.quarter hCK ?_ hL
    exact le_trans (le_add_of_nonneg_right (by positivity))
      ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _))
  have hr : 0 ≤ X.eps ^ (1 / 4 : ℝ) := Real.rpow_nonneg he.le _
  have hε : Cc * (X.M' : ℝ) ^ 2 * (K * X.eps ^ (1 / 4 : ℝ) * X.big ^ m) ≤ 1 := by
    refine le_trans ?_ hq
    calc _ ≤ Cc * X.big ^ 2 * (K * X.eps ^ (1 / 4 : ℝ) * X.big ^ m) := by gcongr
      _ = _ := by ring
  have hκ : Cc * (X.M' : ℝ) ^ 2 * (X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p)) ≤ 1 := by
    refine le_trans ?_ hε
    have h1 : Real.exp (-√X.p) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    have h2 : 1 ≤ K * X.big ^ m := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hN.big)
    calc _ ≤ Cc * (X.M' : ℝ) ^ 2 * (X.eps ^ (1 / 4 : ℝ) * (K * X.big ^ m)) := by
          gcongr
          exact h1.trans h2
      _ = _ := by ring
  have hκ' : Cc * (X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p)) ≤
      (C₁ * K + K + Cc) * X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_nonneg (zero_le_one.trans hC₁) hK0]
  obtain ⟨⟨_, e1, e2⟩, r1, b1, st1, x1, c1⟩ := hX
  obtain ⟨⟨eraw, e1', -⟩, r1', b1', st1', -, c1'⟩ := hP
  have r0 := r1' e v hf
  dsimp only [StepData.onPlane, StepData.onTorus] at r0
  rw [Periods.foldTerms_plane] at r0
  obtain ⟨B2, smooth⟩ := b1.2 e v hf R₁ hR0 hR1 r0
  have r0' := r1' e v hf
  have hb := hL.le_strength (A := 8 * K) (by positivity)
    ((le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _))
  have hinc : ‖((X.increment n : ℝ) : 𝕜)‖ ≤ K := by simpa using b1.1
  obtain ⟨tests, hbguard⟩ := bulkExtraction htests (X.restoration D hf)
    (by rcases hO.admits.order with h | h <;> omega) hu' hs₁0 eraw
    (zero_le_one.trans hN.strength) hb hL.strength_mul_threshold_sq hRsmall hinc B2
  have B1 := smooth tests hbguard (r1 e v hf)
  have B1' := (b1'.2 e v hf R₁ hR0 hR1 r0).2 tests hbguard r0'
  obtain ⟨S1, S2, S3, S4⟩ := st1 e v hf
  obtain ⟨S1', -, -, -⟩ := st1' e v hf
  obtain ⟨J1, J2⟩ := joinChanges cover X.T' hu' hM' e1 hκ hε (c1 e v hf)
  obtain ⟨J1', -⟩ := joinChanges cover Periods.plane hu' hM' e1' hκ hε (c1' e v hf)
  refine ⟨BulkPart.isRegular_iff.2 ⟨(TermFamily.isRegular_iff _).2 ⟨hM', S1', B1'.mono hle⟩,
    J1'.mono hκ', S2, S3⟩, B2.trans hle, (TermFamily.isRegular_iff _).2 ⟨hM', S1, B1.mono hle⟩,
    J1.mono hκ', S4, tests, hbguard, ?_⟩
  intro _ _ V
  have key : ∀ (t vol : 𝕜) (a : PolyCoef) (F' : TermFamily 𝕜 n G'),
      X.T'.strengthForm X.S (X.lvl + 1) X.sym t X.u' a vol F' X.coverOut V *
        NormedSpace.exp (∑ P, (X.restoration D hf).changeOn X.T' X.smoothOut P V) =
      X.T'.strengthForm X.S (X.lvl + 1) X.sym t X.u' a vol F'
        ((X.restoration D hf).coverOn X.T' X.smoothOut X.coverOut) V := fun t vol a F' => by
    unfold Periods.strengthForm
    rw [mul_assoc, ← J2 V]
    rfl
  rw [e2, ← Periods.strengthForm_ofReal, x1 e v hf tests hbguard, key]
  rfl

/-- The same assembly for the ordinary cap used by t.step. -/
theorem restore (h1 : ExpLogDisk.Stmt) (h2 : CoverChanges.Stmt) (h3 : RawError.Stmt)
    (h4 : RestoreBounds.Stmt) (h5 : RestoreStructure.Stmt) (h6 : RestoreExponent.Stmt)
    (h7 : ChangeBounds.Stmt) (htests : RawBulkTests.Stmt) (hS : LargeStep.Stmt) : Restore.At := by
  intro n Cl s hn hCl hs
  obtain ⟨Cs, hCs, h⟩ := restoreDisk h1 h2 h3 h4 h5 h6 h7 htests hS n Cl s hn hCl hs
  exact ⟨Cs, hCs, h.forOrdinary (by omega)⟩

end SigmaModel

