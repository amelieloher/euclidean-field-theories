module

public import SigmaModel.Statements.Step.DiskMajorants
public import SigmaModel.Statements.Step.RestoreAssembly
public import SigmaModel.Statements.Exp.Product

/-! # Assembly of normalized disk restoration (l.count.contract, L7005–L7038). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

open Classical in
private theorem splitTerms_key {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (w : ℝ) (small : Bool) (F : TermFamily ℂ n G)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
    splitRestoredTerms T w small F o P E =
      if (T.HasSmallLift w P ↔ small = true) then F o P E else 0 := by
  classical
  funext V
  by_cases hp : T.HasSmallLift w P ↔ small = true <;> simp [splitRestoredTerms, hp]

open Classical in
private theorem splitCover_key {n : ℕ} {G : Type} [AddCommGroup G]
    (T : Periods G) (w : ℝ) (small : Bool) (F : WeightFamily ℂ n G)
    (P : Finset G) (E : Finset (EdgeOf G)) :
    splitRestoredCover T w small F P E =
      if (T.HasSmallLift w P ↔ small = true) then F P E else 0 := by
  classical
  funext V
  by_cases hp : T.HasSmallLift w P ↔ small = true <;> simp [splitRestoredCover, hp]

/-- Restricting the list to one side of the fixed geometric split preserves its budget.
The weighted partial sum is just the original partial sum over the retained keys. -/
theorem splitRestoredTerms_regular {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {F : TermFamily ℂ n G} {r M : ℕ} {u s δ : ℝ}
    (h : F.IsRegular T r M u s δ) (w : ℝ) (small : Bool) :
    (splitRestoredTerms T w small F).IsRegular T r M u s δ := by
  classical
  refine { scale_pos := h.scale_pos
           supp := ?_
           isLocal := ?_
           invariant := ?_
           smooth := ?_
           bound := ?_ }
  · intro o P E hne
    by_cases hp : T.HasSmallLift w P ↔ small = true
    · exact h.supp o P E (by simpa [splitTerms_key, hp] using hne)
    · exact False.elim (hne (by simp [splitTerms_key, hp]))
  · intro o P E
    by_cases hp : T.HasSmallLift w P ↔ small = true
    · simpa [splitTerms_key, hp] using h.isLocal o P E
    · simp [splitTerms_key, hp, DependsOn]
  · intro o P E g V
    by_cases hp : T.HasSmallLift w P ↔ small = true
    · simpa [splitTerms_key, hp] using h.invariant o P E g V
    · simp [splitTerms_key, hp]
  · intro o P E V hV m A
    by_cases hp : T.HasSmallLift w P ↔ small = true
    · simpa [splitTerms_key, hp] using h.smooth o P E V hV m A
    · simpa [splitTerms_key, hp] using
        (contDiffAt_const : ContDiffAt ℝ r (fun _ : Fin m → ℝ => (0 : ℂ)) 0)
  · obtain ⟨N, hN, hsum⟩ := h.bound
    refine ⟨fun o P E => if T.HasSmallLift w P ↔ small = true then N o P E else 0, ?_, ?_⟩
    · intro o P E
      by_cases hp : T.HasSmallLift w P ↔ small = true
      · simpa [splitTerms_key, hp] using hN o P E
      · simp only [splitTerms_key, hp, ↓reduceIte, Periods.JetLe]
        refine ⟨fun _ => 0, by simp, ?_⟩
        simp
    · intro o S
      classical
      simpa only [Finset.sum_filter, mul_ite, mul_zero] using
        hsum o (S.filter fun p => T.HasSmallLift w p.1 ↔ small = true)

/-- The signed-cover split also preserves the full budget. -/
theorem splitRestoredCover_regular {n : ℕ} {G : Type} [AddCommGroup G]
    {T : Periods G} {F : WeightFamily ℂ n G} {M : ℕ} {u s κ : ℝ}
    (h : F.IsRegular T M u s κ) (w : ℝ) (small : Bool) :
    (splitRestoredCover T w small F).IsRegular T M u s κ := by
  classical
  refine { scale_pos := h.scale_pos
           measurable := ?_
           isLocal := ?_
           active := ?_
           invariant := ?_
           bound := ?_ }
  · intro P E
    by_cases hp : T.HasSmallLift w P ↔ small = true
    · simpa [splitCover_key, hp] using h.measurable P E
    · simp only [splitCover_key, hp, ↓reduceIte]
      exact measurable_const
  · intro P E
    by_cases hp : T.HasSmallLift w P ↔ small = true
    · simpa [splitCover_key, hp] using h.isLocal P E
    · simp [splitCover_key, hp, DependsOn]
  · intro P E V hne
    by_cases hp : T.HasSmallLift w P ↔ small = true
    · exact h.active P E V (by simpa [splitCover_key, hp] using hne)
    · exact False.elim (hne (by simp [splitCover_key, hp]))
  · intro P E g V
    by_cases hp : T.HasSmallLift w P ↔ small = true
    · simpa [splitCover_key, hp] using h.invariant P E g V
    · simp [splitCover_key, hp]
  · obtain ⟨N, hN, hsum⟩ := h.bound
    refine ⟨fun P E => if T.HasSmallLift w P ↔ small = true then N P E else 0, ?_, ?_⟩
    · intro P E V
      by_cases hp : T.HasSmallLift w P ↔ small = true
      · simpa [splitCover_key, hp] using hN P E V
      · simp [splitCover_key, hp]
    · intro x S hS
      simpa only [Finset.sum_filter, mul_ite, mul_zero] using
        hsum x (S.filter fun p => T.HasSmallLift w p.1 ↔ small = true)
          (fun p hp => hS p ((Finset.mem_filter.mp hp).1))

/-- Reality of the literal restoration, with the real input condition at each parameter.
The raw weights integrate real integrands, and the tests, folds, exponential and strength
prefactors preserve the real subfield. The two restrictions keep this property. -/
def RestoredDiskReality.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ =>
      ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (D : BulkPart ℂ n)
        (X : StepOn ℂ n G G') (r : ℕ) (δ κ w : ℝ), X.IsOver X₀ D r K δ κ w true →
        ∀ (e v : Amb n) (h : IsFrame e v),
          let R := X₀.restoration D h
          let Y := X₀.nextBulk D h
          R.RawTestsSummable → ‖R.strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4 →
          RestoredRealData D X.F X.K → R.strength.im = 0 ∧
            ∀ small : Bool, RestoredRealData Y
              (splitRestoredTerms X.T' w small (R.smoothOn X.T' X.smoothOut))
              (splitRestoredCover X.T' w small (R.coverOn X.T' X.smoothOut X.coverOut))

/-- The pointwise output, at the original restoration budget, before choosing any disk. -/
def DiskPointwiseAt (n m : ℕ) (s Cs K : ℝ) (X₀ : StepData) : Prop :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (D : BulkPart ℂ n)
    (X : StepOn ℂ n G G') (r : ℕ) (δ κ w : ℝ), X.IsOver X₀ D r K δ κ w true →
    ∀ (e v : Amb n) (h : IsFrame e v),
      let R := X₀.restoration D h
      let Y := X₀.nextBulk D h
      let F := R.smoothOn X.T' X.smoothOut
      let W := R.coverOn X.T' X.smoothOut X.coverOut
      let A := Cs / (X₀.g.side : ℝ) ^ 2 * δ + K * X₀.eps ^ 6 * X₀.big ^ m
      let B := K * X₀.eps ^ (1 / 4 : ℝ) * Real.exp (-√X₀.p)
      R.RawTestsSummable ∧ ‖R.strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4 ∧
      Y.IsRegular X₀.sym r X₀.M' X₀.u' s A B ∧ Y.Agrees X.T' w F W ∧
      (∀ small : Bool, (splitRestoredTerms X.T' w small F).IsRegular X.T' r X₀.M' X₀.u' s A ∧
        (splitRestoredCover X.T' w small W).IsRegular X.T' X₀.M' X₀.u' s B) ∧
      (RestoredRealData D X.F X.K → R.strength.im = 0 ∧
        ∀ small : Bool, RestoredRealData Y (splitRestoredTerms X.T' w small F)
          (splitRestoredCover X.T' w small W)) ∧
      ∀ [Fintype G] [Fintype G'],
        Integrable (X.T.densityForm X₀.S X₀.lvl X₀.sym X₀.b X₀.u X₀.poly D.vol X.F X.K)
          (productUnif G n) ∧
        ∀ V, X₀.g.observe X.T X.T' X₀.b
            (X.T.densityForm X₀.S X₀.lvl X₀.sym X₀.b X₀.u X₀.poly D.vol X.F X.K) V =
          X.T'.strengthForm X₀.S (X₀.lvl + 1) X₀.sym R.strength X₀.u' R.poly Y.vol F W V

/-- The scalar, smooth and signed-cover holomorphy obligations for one affine line.
They are independent of the chosen output budget, after the pointwise guards are known. -/
def DiskHolomorphicAt (n : ℕ) (K : ℝ) (X₀ : StepData) (part : Fin 3) : Prop :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (T : Periods G) (T' : Periods G')
    (D₀ D₁ : BulkPart ℂ n) (F₀ F₁ : TermFamily ℂ n G) (K₀ K₁ : WeightFamily ℂ n G)
    (r : ℕ) (δ κ w : ℝ) (U : Set ℂ), IsOpen U →
    let D := fun z : ℂ =>
      (⟨D₀.vol + z * D₁.vol, D₀.smooth + z • D₁.smooth, D₀.cover + z • D₁.cover⟩ :
        BulkPart ℂ n)
    let X := fun z : ℂ => X₀.onTorus T T' (F₀ + z • F₁) (K₀ + z • K₁)
    (∀ z ∈ U, (X z).IsOver X₀ (D z) r K δ κ w true) →
    ∀ (e v : Amb n) (h : IsFrame e v),
      let R := fun z => X₀.restoration (D z) h
      let Y := fun z => X₀.nextBulk (D z) h
      let F := fun z => (R z).smoothOn T' (X z).smoothOut
      let W := fun z => (R z).coverOn T' (X z).smoothOut (X z).coverOut
      (∀ z ∈ U, (R z).RawTestsSummable ∧ ‖(R z).strength - (X₀.b : ℂ)‖ ≤ X₀.b / 4) →
      if part = 0 then
        DifferentiableOn ℂ (fun z => (R z).strength) U ∧
          DifferentiableOn ℂ (fun z => (Y z).vol) U
      else if part = 1 then
        DiskSmoothJets Periods.plane X₀.u' r U (fun z => (Y z).smooth) ∧
          ∀ small : Bool, DiskSmoothJets T' X₀.u' r U (fun z => splitRestoredTerms T' w small (F z))
      else
        (∀ P E V, DifferentiableOn ℂ (fun z => (Y z).cover P E V) U) ∧
          ∀ small : Bool, ∀ P E V,
            DifferentiableOn ℂ (fun z => splitRestoredCover T' w small (W z) P E V) U

/-- Remaining holomorphic regrouping, at common thresholds. First use the absolute bulk tests
to obtain the two scalar functions, then sum the differentiated counterterm folds using their
identity. For the covers sum the holomorphic mask-change fibers before the final joins.
Exp supplies the raw values and jets on the same affine line. Part 0 is the scalar extraction,
part 1 the smooth folds, and part 2 the mask changes and cover joins. -/
def RestoredDiskHolomorphic.At (part : Fin 3) : Prop :=
  HolomorphicOutput.Stmt → HolomorphicJetOutput.Stmt → RestoredDiskSums.Stmt →
  RestoredMaskChangeDiskSums.Stmt → RestoredCounterJets.Stmt → RestoredJoinMajorants.Stmt →
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    Uniformly n Cl fun _ K X₀ => DiskHolomorphicAt n K X₀ part

/-- `RestoredDiskHolomorphic` for every value of the parameter: the target of the proof. -/
def RestoredDiskHolomorphic.Stmt : Prop := ∀ (part : Fin 3), RestoredDiskHolomorphic.At part

/-- The linear input budgets and disk admission are uniform when the thresholds are enlarged. -/
private theorem diskPointwise_mono {n : ℕ} {s Cs : ℝ} :
    IsMonotoneBound (fun m K X₀ => DiskPointwiseAt n m s Cs K X₀) := by
  intro m m' K K' X₀ hX hm hK hKK H G G' _ _ D X r δ κ w hO e v hf
  obtain ⟨ht, hb, hB, hA, hSplit, hReal, hDen⟩ :=
    H G G' D X r δ κ w (hO.mono hKK) e v hf
  have hδ : Cs / (X₀.g.side : ℝ) ^ 2 * δ + K * X₀.eps ^ 6 * X₀.big ^ m ≤
      Cs / (X₀.g.side : ℝ) ^ 2 * δ + K' * X₀.eps ^ 6 * X₀.big ^ m' :=
    add_le_add le_rfl (hX.error_le hm (zero_le_one.trans hK) hKK (pow_nonneg hX.eps_pos.le 6))
  have hκ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hKK (Real.rpow_nonneg hX.eps_pos.le (1 / 4 : ℝ)))
      (Real.exp_pos (-√X₀.p)).le
  exact ⟨ht, hb, hB.mono hδ hκ, hA, fun small =>
    ⟨(hSplit small).1.mono hδ, (hSplit small).2.mono hκ⟩, hReal, hDen⟩

/-- Disk admission is monotone for the holomorphic part, whose conclusion has no numeric budget. -/
private theorem diskHolomorphic_mono (n : ℕ) (part : Fin 3) :
    IsMonotoneBound (fun _ K X₀ => DiskHolomorphicAt n K X₀ part) := by
  intro _ _ K K' X₀ _ _ _ hKK H G G' _ _ T T' D₀ D₁ F₀ F₁ K₀ K₁ r δ κ w U hU
  dsimp only
  intro hO
  exact H G G' T T' D₀ D₁ F₀ F₁ K₀ K₁ r δ κ w U hU
    (fun z hz => (hO z hz).mono hKK)

/-- The pointwise half of the normalized disk result from Restore and input integrability.
Reality of the literal complex update is a separate named proof obligation. -/
theorem restoredDiskPointwise (hR : Restore.At true) (hI : InputDensityIntegrable.Stmt)
    (hReal : RestoredDiskReality.Stmt)
    (n : ℕ) (Cl : StepClass) (s : ℝ) (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    ∃ Cs : ℝ, 0 < Cs ∧ Uniformly n Cl fun m K X₀ => DiskPointwiseAt n m s Cs K X₀ := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨Cs, hCs, hR⟩ := hR n Cl s hn hCl hs
  have hI := ForDiskSteps.forBulk hn2 (hI n Cl hn hCl)
  have hi := Uniformly.and hn2 hI (hReal n Cl hn hCl)
    (by
      intro _ _ K K' X₀ _ _ _ hKK H 𝕜 _ G G' _ _ D X r δ κ w hO
      exact H 𝕜 G G' D X r δ κ w (hO.mono hKK))
    (by
      intro _ _ K K' X₀ _ _ _ hKK H G G' _ _ D X r δ κ w hO
      exact H G G' D X r δ κ w (hO.mono hKK))
  have all := Uniformly.and hn2 hR hi (by
    intro m m' K K' X₀ hX hm hK hKK H 𝕜 _ G G' _ _ D X r δ κ w hO
    obtain ⟨hinc, H⟩ := H 𝕜 G G' D X r δ κ w (hO.mono hKK)
    refine ⟨hinc.trans hKK, fun e v hf => ?_⟩
    obtain ⟨hB, hshift, hF, hW, hA, ht, hb, hd⟩ := H e v hf
    have hδ : Cs / (X₀.g.side : ℝ) ^ 2 * δ + K * X₀.eps ^ 6 * X₀.big ^ m ≤
        Cs / (X₀.g.side : ℝ) ^ 2 * δ + K' * X₀.eps ^ 6 * X₀.big ^ m' :=
      add_le_add le_rfl (hX.error_le hm (zero_le_one.trans hK) hKK (pow_nonneg hX.eps_pos.le 6))
    have hκ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKK (Real.rpow_nonneg hX.eps_pos.le (1 / 4 : ℝ)))
      (Real.exp_pos (-√X₀.p)).le
    exact ⟨hB.mono hδ hκ, hshift.trans hδ, hF.mono hδ, hW.mono hκ, hA, ht, hb, hd⟩)
    (by
      intro _ _ K K' X₀ _ _ _ hKK H
      exact ⟨fun 𝕜 _ G G' _ _ D X r δ κ w hO => H.1 𝕜 G G' D X r δ κ w (hO.mono hKK),
        fun G G' _ _ D X r δ κ w hO => H.2 G G' D X r δ κ w (hO.mono hKK)⟩)
  refine ⟨Cs, hCs, Uniformly.mono hn2 all ?_⟩
  intro m K X₀ _ _ H G G' _ _ D X r δ κ w hO e v hf
  obtain ⟨hB, _, hF, hW, hA, ht, hb, hd⟩ := (H.1 ℂ G G' D X r δ κ w hO).2 e v hf
  refine ⟨ht, hb, hB, hA, fun small =>
    ⟨splitRestoredTerms_regular hF w small, splitRestoredCover_regular hW w small⟩,
    H.2.2 G G' D X r δ κ w hO e v hf ht hb, ?_⟩
  intro _ _
  refine ⟨?_, hd⟩
  have hi := H.2.1 ℂ G G' D X r δ κ w hO D.vol
  obtain rfl := hO.data
  exact hi

/-- Assemble the disk restoration from the named domain and analytic inputs.
Only the holomorphic regrouping and reality of the complex update remain analytic premises;
the pointwise budgets, common thresholds, and disk guard are assembled here. -/
theorem restoredDisk (hR : Restore.At true) (hI : InputDensityIntegrable.Stmt)
    (hO : HolomorphicOutput.Stmt) (hJ : HolomorphicJetOutput.Stmt)
    (hS : RestoredDiskSums.Stmt) (hM : RestoredMaskChangeDiskSums.Stmt)
    (hC : RestoredCounterJets.Stmt) (hK : RestoredJoinMajorants.Stmt)
    (hH : ∀ part : Fin 3, RestoredDiskHolomorphic.At part) (hReal : RestoredDiskReality.Stmt) :
    RestoredDisk.Stmt := by
  intro n Cl s hn hCl hs
  obtain ⟨Cs, hCs, point⟩ := restoredDiskPointwise hR hI hReal n Cl s hn hCl hs
  have hn2 : 2 ≤ n := by omega
  have hol := fun part => hH part hO hJ hS hM hC hK n Cl hn hCl
  have hol12 := Uniformly.and hn2 (hol 1) (hol 2)
    (diskHolomorphic_mono n 1) (diskHolomorphic_mono n 2)
  have mono12 : IsMonotoneBound
      (fun _ K X₀ => DiskHolomorphicAt n K X₀ 1 ∧ DiskHolomorphicAt n K X₀ 2) :=
    fun m m' K K' X hX hm hK hKK h =>
      ⟨diskHolomorphic_mono n 1 m m' K K' X hX hm hK hKK h.1,
        diskHolomorphic_mono n 2 m m' K K' X hX hm hK hKK h.2⟩
  have hol012 := Uniformly.and hn2 (hol 0) hol12 (diskHolomorphic_mono n 0) mono12
  have both := Uniformly.and hn2 point hol012 diskPointwise_mono
    (fun m m' K K' X hX hm hK hKK h =>
      ⟨diskHolomorphic_mono n 0 m m' K K' X hX hm hK hKK h.1,
        mono12 m m' K K' X hX hm hK hKK h.2⟩)
  refine ⟨Cs, hCs, Uniformly.mono (by omega) both ?_⟩
  intro m K X₀ _ _ H G G' _ _ T T' D₀ D₁ F₀ F₁ K₀ K₁ r δ κ w δ' κ' a radius radius' _ _
  dsimp only
  intro hA hδ hκ e v hf
  have point := fun z hz => H.1 G G'
    ⟨D₀.vol + z * D₁.vol, D₀.smooth + z • D₁.smooth, D₀.cover + z • D₁.cover⟩
    (X₀.onTorus T T' (F₀ + z • F₁) (K₀ + z • K₁)) r δ κ w (hA z hz) e v hf
  have hguard := fun z hz => And.intro (point z hz).1 (point z hz).2.1
  obtain ⟨h1, h2⟩ := H.2.1 G G' T T' D₀ D₁ F₀ F₁ K₀ K₁ r δ κ w
    (Metric.ball a radius') Metric.isOpen_ball hA e v hf hguard
  obtain ⟨h3, h5s⟩ := H.2.2.1 G G' T T' D₀ D₁ F₀ F₁ K₀ K₁ r δ κ w
    (Metric.ball a radius') Metric.isOpen_ball hA e v hf hguard
  obtain ⟨h4, h5k⟩ := H.2.2.2 G G' T T' D₀ D₁ F₀ F₁ K₀ K₁ r δ κ w
    (Metric.ball a radius') Metric.isOpen_ball hA e v hf hguard
  refine ⟨h1, h2, h3, h4, fun small => ⟨h5s small, h5k small⟩, fun z hz => ?_⟩
  obtain ⟨_, hb, hr, ha, hsplit, hreal, hd⟩ := point z hz
  exact ⟨hb, hr.mono hδ hκ, ha, fun small =>
    ⟨(hsplit small).1.mono hδ, (hsplit small).2.mono hκ⟩, hreal, hd⟩

end SigmaModel





