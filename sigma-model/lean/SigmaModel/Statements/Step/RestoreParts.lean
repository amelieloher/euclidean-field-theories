module

public import SigmaModel.Statements.Step.RawTransport
public import SigmaModel.Statements.Step.NominalFold

/-! Independent restoration obligations (l.step.restore, L2075–L2137). -/

@[expose] public section


namespace SigmaModel


/-- Smooth locality and the two bulk conditions can be established before comparing the covers. -/
def RestoreSmoothStructure.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {_} _ {_ _} _ _ _ _ r _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
        let R := X₀.restoration D h
        (R.smoothOn X.T' X.smoothOut).IsLocal X.T' r X₀.u' ∧
          (X₀.nextBulk D h).IsCovariant X₀.sym ∧ (X₀.nextBulk D h).smooth.IsNormalised

open Classical in
/-- Restored agreement with separate obligations for smooth keys and the signed cover.
The cover branch uses CoverChangesAbsolute, with common scalar subtractions. -/
def RestoredAgreement.At (cover : Bool) : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ _ _ _ _ w X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
        let R := X₀.restoration D h
        let B := X₀.nextBulk D h
        let C : BulkPart 𝕜 n := if cover then ⟨B.vol, 0, B.cover⟩
          else ⟨B.vol, B.smooth, 0⟩
        C.Agrees X.T' w (if cover then 0 else R.smoothOn X.T' X.smoothOut)
          (if cover then R.coverOn X.T' X.smoothOut X.coverOut else 0)

/-- `RestoredAgreement` for every value of the parameter: the target of the proof. -/
def RestoredAgreement.Stmt : Prop := ∀ (cover : Bool), RestoredAgreement.At cover

/-- The separate smooth and cover identities imply the original joint agreement. -/
theorem restoreStructure (hS : RestoreSmoothStructure.Stmt) (hF : RestoredAgreement.At false)
    (hK : RestoredAgreement.At true) : RestoreStructure.Stmt := by
  intro n Cl hn hCl
  have hn2 : 2 ≤ n := by omega
  have mono : ∀ {Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type}
      [AddCommGroup G] [AddCommGroup G'], ℕ → ℝ → ℝ → ℝ → StepData →
        BulkPart 𝕜 n → StepOn 𝕜 n G G' → Prop},
      BulkMono (disk := true) n (fun _ _ r δ κ w X₀ D X => Q r δ κ w X₀ D X) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h
  have H := (hS n Cl hn hCl).and hn2 ((hF n Cl hn hCl).and hn2 (hK n Cl hn hCl) mono mono)
    mono (mono.and mono)
  exact Uniformly.mono hn2 H fun _ _ _ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO e v h => by
    obtain ⟨hm, hf, hk⟩ := H 𝕜 G G' D X r δ κ w hO
    obtain ⟨hl, hc, hn⟩ := hm e v h
    exact ⟨hl, hc, hn, fun P E hs he q =>
      ⟨((hf e v h) P E hs he q).1, ((hk e v h) P E hs he q).2⟩⟩

/-- The bulk shift estimate and the smooth normalization estimate with common constants.
The shift needs only the plane bound. The smooth estimate uses the tested counterterm fold
and the prefactor estimate of NominalTerms. -/
def RestoreBoundsParts.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s → ∃ C : ℝ, 1 ≤ C ∧
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ K r _ _ _ X₀ D X =>
      |X₀.increment n| ≤ K ∧ ∀ (e v : Amb n) (h : IsFrame e v) (R₀ : ℝ), 0 ≤ R₀ → R₀ ≤ 1 →
        let R := X₀.restoration D h
        let N := R.nominal ((X₀.drop n : ℝ) : 𝕜) ((X₀.increment n : ℝ) : 𝕜)
        ((R.raw - N).gather Periods.plane X₀.M').NormLe Periods.plane r X₀.M' X₀.u' s R₀ →
          (X₀.u' ^ 2 * ‖R.shift - ((X₀.increment n : ℝ) : 𝕜)‖ ≤ C * R₀) ∧
          (R.RawTestsSummable → ‖R.strength - (X₀.b : 𝕜)‖ ≤ X₀.b / 4 →
            ((X.smoothOut - X.T'.foldTerms N).gather X.T' X₀.M').NormLe
            X.T' r X₀.M' X₀.u' s R₀ →
              (R.smoothOn X.T' X.smoothOut).NormLe X.T' r X₀.M' X₀.u' s (C * R₀))

theorem restoreBounds (h : RestoreBoundsParts.Stmt) : RestoreBounds.Stmt := by
  intro n Cl s hn hCl hs
  obtain ⟨C, hC, H⟩ := h n Cl s hn hCl hs
  refine ⟨C, hC, Uniformly.mono (by omega) H ?_⟩
  intro _ _ _ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO
  obtain ⟨hi, hr⟩ := H 𝕜 G G' D X r δ κ w hO
  exact ⟨hi, fun e v h R h0 h1 hp => hr e v h R h0 h1 hp⟩

/-- Locality and a long-bond witness for each nonzero mask change. The kinetic
witness comes from the mask radius, and the gather witness from the two short tests. -/
def ChangeGeometry.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForBulk (disk := true) n Cl fun {_} _ {_ G'} _ _ _ _ _ _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
      let A := (X₀.restoration D h).changeOn X.T' X.smoothOut
      (∀ P, Measurable (A P)) ∧ (∀ P, DependsOn (A P) (P : Set G')) ∧
        (∀ P (g : Amb n ≃ₗᵢ[ℝ] Amb n) V, A P (rotConfig g V) = A P V) ∧
        ∀ P V, A P V ≠ 0 → P.Nonempty ∧ X.T'.Connected P ∧
          ∃ f ∈ X.T'.bondsIn P, X₀.u' < ‖X.T'.diff V f‖

/-- The site budget of the changes, after the kinetic and bulk affine bounds. -/
def ChangeSiteBounds.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    ForBulk (disk := true) n Cl fun {_} _ {_ G'} _ _ m K _ _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
      let A := (X₀.restoration D h).changeOn X.T' X.smoothOut
      ∃ d : Finset G' → ℝ, (∀ P V, ‖A P V‖ ≤ d P) ∧
        SiteLe X.T' X₀.M' s id d (K * X₀.eps ^ (1 / 4 : ℝ) * X₀.big ^ m)

/-- Separate the kinetic mask transfers from the gather and affine-subtraction terms.
The active long bond for the kinetic term is within the radius of the kinetic test. -/
def ChangeComponentBounds.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    ForBulk (disk := true) n Cl fun {_} _ {_ G'} _ _ m K _ _ _ _ X₀ D X =>
      ∀ (e v : Amb n) (h : IsFrame e v),
      let R := X₀.restoration D h
      let N := K * X₀.eps ^ (1 / 4 : ℝ) * X₀.big ^ m / 2
      let kinetic := fun (P : Finset G') V =>
        R.shift * ∑ Y ∈ P, X.T'.foldChanges R.energyChange Y P V
      let remaining := fun P V => R.changeOn X.T' X.smoothOut P V - kinetic P V
      (∃ d : Finset G' → ℝ, (∀ P V, ‖kinetic P V‖ ≤ d P) ∧
        SiteLe X.T' X₀.M' s id d N) ∧
      (∃ d : Finset G' → ℝ, (∀ P V, ‖remaining P V‖ ≤ d P) ∧
        SiteLe X.T' X₀.M' s id d N)

theorem changeSiteBounds (h : ChangeComponentBounds.Stmt) : ChangeSiteBounds.Stmt := by
  intro n Cl s hn hCl hs
  exact Uniformly.mono (by omega) (h n Cl s hn hCl hs) fun _ _ _ _ _ H 𝕜 _ G G' _ _
    D X r δ κ w hO e v hf => by
      obtain ⟨⟨d, hd, hds⟩, ⟨f, hF, hFs⟩⟩ := H 𝕜 G G' D X r δ κ w hO e v hf
      refine ⟨fun P => d P + f P, ?_, ?_⟩
      · intro P V
        have h := add_le_add (hd P V) (hF P V)
        have h' := (norm_add_le _ _).trans h
        rw [add_comm, sub_add_cancel] at h'
        exact h'
      · intro y Y hY
        have h := add_le_add (hds y Y hY) (hFs y Y hY)
        simpa only [mul_add, Finset.sum_add_distrib, add_halves] using h

theorem changeBounds (hg : ChangeGeometry.Stmt) (hb : ChangeSiteBounds.Stmt) :
    ChangeBounds.Stmt := by
  intro n Cl s hn hCl hs
  have hn2 : 2 ≤ n := by omega
  have H := (hg n Cl hn hCl).and hn2 (hb n Cl s hn hCl hs)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) ?_
  · exact Uniformly.mono hn2 H fun _ _ _ _ _ H 𝕜 _ G G' _ _ D X r δ κ w hO e v h => by
      obtain ⟨hg, hb⟩ := H 𝕜 G G' D X r δ κ w hO
      obtain ⟨h1, h2, h3, h4⟩ := hg e v h
      exact ⟨h1, h2, h3, h4, hb e v h⟩
  · intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hK' _ h e v hf
    obtain ⟨d, hd, hs⟩ := h e v hf
    exact ⟨d, hd, fun y Y hY => (hs y Y hY).trans
      (hX.error_le hm (zero_le_one.trans hK) hK' (Real.rpow_nonneg hX.eps_pos.le _))⟩

end SigmaModel

