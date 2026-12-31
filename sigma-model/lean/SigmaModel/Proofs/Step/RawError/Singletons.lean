module

public import SigmaModel.Proofs.Step.Tail.SmoothSingles
public import SigmaModel.Proofs.Step.Long.Proof
public import SigmaModel.Proofs.Exp.Components.WeightLocal
public import SigmaModel.Proofs.Exp.Invariant.Proof
public import SigmaModel.Proofs.Exp.SmoothTerms.Geometry
public import SigmaModel.Proofs.Exp.LogSmooth.Grouping
public import SigmaModel.Proofs.Count.RawTail.ScaleInput
public import SigmaModel.Statements.Exp.AssemblyWeights
public import SigmaModel.Defs.Step.Over
public import SigmaModel.Proofs.Step.RawError.Gather

/-! Locality of the finite smooth singleton list (L1799–L1804, L1820–L1823).
Only the smooth singleton integral is required for this estimate. -/

public section

namespace SigmaModel.RawError

open Classical Bg.Polymer

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n r : ℕ} {δ : ℝ} (X : StepOn 𝕜 n G G')

private theorem singleton_valid (Y : G') (R : Finset G') :
    X.ValidSel {StepLabel.term .smooth Y R 0} := by
  constructor <;> simp
  aesop

private theorem weight_fibre (Y : G') (R P : Finset G')
    (hP : X.supp (.term .smooth Y R 0) = P) :
    X.selections.weight {StepLabel.term .smooth Y R 0} =
      X.weightIn P {StepLabel.term .smooth Y R 0} := by
  simp [StepOn.selections, supportUnion, hP]

private theorem outside_zero (Y : G') (P : Finset G') (E : Finset (EdgeOf G'))
    (V : Config G' n) (h : ¬ ∀ e ∈ E, ‖X.T'.diff V e‖ < 4 * X.u') :
    X.smoothSingles Y P E V = 0 := by
  unfold StepOn.smoothSingles Selections.smoothPart
  rw [ite_eq_right h]

private theorem singleton_dep (hL : ∀ C, X.ValidSel C →
    DependsOn (X.selections.weight C) (supportUnion X.supp C : Set G'))
    (Y : G') (P : Finset G') (E : Finset (EdgeOf G')) :
    DependsOn (X.smoothSingles Y P E) (X.T'.sites E : Set G') := by
  intro V W hVW
  have he (e : EdgeOf G') (he : e ∈ E) : X.T'.diff V e = X.T'.diff W e :=
    LogSmooth.chord_local (T := X.T') E (fun x hx => hVW x hx) e he
  have hiff : (∀ e ∈ E, ‖X.T'.diff V e‖ < 4 * X.u') ↔
      ∀ e ∈ E, ‖X.T'.diff W e‖ < 4 * X.u' := by
    constructor
    · intro h e he'
      rw [← he e he']
      exact h e he'
    · intro h e he'
      rw [he e he']
      exact h e he'
  by_cases hV : ∀ e ∈ E, ‖X.T'.diff V e‖ < 4 * X.u'
  · rw [StepTail.singles_sum X _ _ _ _ hV, StepTail.singles_sum X _ _ _ _ (hiff.mp hV)]
    split_ifs with hE
    · congr 1
      apply Finset.sum_congr rfl
      intro R hR
      have hP := (Finset.mem_filter.mp hR).2
      rw [← weight_fibre X Y R P hP]
      apply hL _ (singleton_valid X Y R)
      intro x hx
      apply hVW
      have hsites := (SelectionTests.proof 𝕜 n G G' X).2.1 (.term .smooth Y R 0)
      rw [hP] at hsites
      rw [hE, hsites]
      simpa [supportUnion, hP] using hx
    · rfl
  · rw [outside_zero X _ _ _ _ hV, outside_zero X _ _ _ _ (fun h => hV (hiff.mpr h))]

private theorem singleton_inv (hI : ∀ C (g : Amb n ≃ₗᵢ[ℝ] Amb n) V,
    X.selections.weight C (rotConfig g V) = X.selections.weight C V)
    (Y : G') (P : Finset G') (E : Finset (EdgeOf G'))
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config G' n) :
    X.smoothSingles Y P E (rotConfig g V) = X.smoothSingles Y P E V := by
  by_cases hV : ∀ e ∈ E, ‖X.T'.diff V e‖ < 4 * X.u'
  · have hW : ∀ e ∈ E, ‖X.T'.diff (rotConfig g V) e‖ < 4 * X.u' := by
      simpa only [LogSmooth.chord_invariant] using hV
    rw [StepTail.singles_sum X _ _ _ _ hW, StepTail.singles_sum X _ _ _ _ hV]
    split_ifs
    · congr 1
      apply Finset.sum_congr rfl
      intro R hR
      rw [← weight_fibre X Y R P (Finset.mem_filter.mp hR).2]
      exact hI _ _ _
    · rfl
  · have hW : ¬ ∀ e ∈ E, ‖X.T'.diff (rotConfig g V) e‖ < 4 * X.u' := by
      simpa only [LogSmooth.chord_invariant] using hV
    rw [outside_zero X _ _ _ _ hW, outside_zero X _ _ _ _ hV]

private theorem moved_support (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (Y : G') (P : Finset G') (x : G) (Q : Finset G) (B : Finset (EdgeOf G))
    (hx : x ∈ X.sites {Y}) (hP : X.regionOf x Q = P) (hf : X.F x Q B ≠ 0) :
    Y ∈ X.T'.sites (X.T'.bondsIn P) ∧ X.T'.sites (X.T'.bondsIn P) ⊆ P ∧
      X.T'.Connected P := by
  have hxY : X.T.blockOf X.g X.T' x = Y :=
    Finset.mem_singleton.mp ((Margins.mem_sites_iff_parent X hg hc {Y} x).mp hx)
  have hs := hF.supp x Q B hf
  let R := blocksOf X.g X.T X.T' Q
  have hY : Y ∈ R := hxY ▸ Finset.mem_image_of_mem _ (hs.2.1 hs.1)
  have he : X.supp (.term .smooth Y R 0) = P := by
    simpa [StepOn.regionOf, StepOn.placeOf, StepOn.supp, StepOn.place, StepLabel.IsMark, hxY, R]
      using hP
  have hsites := (SelectionTests.proof 𝕜 n G G' X).2.1 (.term .smooth Y R 0)
  rw [he] at hsites
  have hY' := ExpSmoothTerms.anchor_mem_support X Y R
  rw [he] at hY'
  refine ⟨by rwa [hsites], hsites.le, ?_⟩
  rw [← he]
  simpa [StepOn.supp, StepOn.place, StepLabel.IsMark, Finset.insert_eq_of_mem hY, R] using
    ExpTail.wide_connected X.T' X.g X.M _ (ExpSmoothTerms.blocks_connected X hg hc hs.2.2)

private theorem singleton_support (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ) (Y : G') (P : Finset G')
    (E : Finset (EdgeOf G')) (V : Config G' n)
    (hEq : X.smoothSingles Y P E V = if E = X.T'.bondsIn P then
      ∑ x ∈ X.sites {Y}, ∑ Q ∈ (X.sites P).powerset.filter fun Q => X.regionOf x Q = P,
        ∑ B ∈ (X.edges P).powerset, X.moved x Q B (X.F x Q B) Set.univ V else 0)
    (hne : X.smoothSingles Y P E V ≠ 0) :
    Y ∈ X.T'.sites E ∧ X.T'.sites E ⊆ P ∧ X.T'.Connected P := by
  rw [hEq] at hne
  split at hne
  next hE =>
    obtain ⟨x, hx, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨Q, hQ, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨B, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hf : X.F x Q B ≠ 0 := by
      intro hf
      exact hn (by simp [StepOn.moved, hf])
    rw [hE]
    exact moved_support X hg hc hF Y P x Q B hx (Finset.mem_filter.mp hQ).2 hf
  next => exact (hne rfl).elim

private theorem singleton_smooth (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hMove : ∀ x Q B (f : Config G n → 𝕜) N, X.T.IsTermAt r X.u x Q B f N →
      ∀ V, (∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') →
        ∀ m (A : Fin m → G' → Skew n),
          ContDiffAt ℝ r (fun z => X.moved x Q B f Set.univ (rotateSpins A z V)) 0)
    (Y : G') (P : Finset G') (E : Finset (EdgeOf G'))
    (hEq : ∀ V, (∀ f ∈ E, ‖X.T'.diff V f‖ < 4 * X.u') →
      X.smoothSingles Y P E V = if E = X.T'.bondsIn P then
        ∑ x ∈ X.sites {Y}, ∑ Q ∈ (X.sites P).powerset.filter fun Q => X.regionOf x Q = P,
          ∑ B ∈ (X.edges P).powerset, X.moved x Q B (X.F x Q B) Set.univ V else 0)
    (hu : 0 < X.u') (V : Config G' n)
    (hV : ∀ f ∈ E, ‖X.T'.diff V f‖ < 4 * X.u') (m : ℕ) (A : Fin m → G' → Skew n) :
    ContDiffAt ℝ r (fun z => X.smoothSingles Y P E (rotateSpins A z V)) 0 := by
  have heq := (LogSmooth.rotate_good hu V hV m A).mono fun z hz => hEq _ hz
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  by_cases hE : E = X.T'.bondsIn P
  · simp only [ite_eq_left hE]
    apply ContDiffAt.sum
    intro x _
    apply ContDiffAt.sum
    intro Q hQ
    apply ContDiffAt.sum
    intro B _
    by_cases hzero : X.F x Q B = 0
    · simpa [StepOn.moved, hzero] using
        (contDiffAt_const : ContDiffAt ℝ r (fun _ : Fin m → ℝ => (0 : 𝕜)) 0)
    obtain ⟨N, hj, _⟩ := hF.bound
    have ht : X.T.IsTermAt r X.u x Q B (X.F x Q B) (N x Q B) :=
      ⟨hF.supp x Q B hzero, hF.isLocal x Q B, hF.invariant x Q B,
        hF.smooth x Q B, hj x Q B⟩
    apply hMove x Q B _ _ ht V _ m A
    rwa [(Finset.mem_filter.mp hQ).2, ← hE]
  · simpa only [ite_eq_right hE] using
      (contDiffAt_const : ContDiffAt ℝ r (fun _ : Fin m → ℝ => (0 : 𝕜)) 0)

private theorem plain_mono (n : ℕ)
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop) :
    IsMonotoneForDiskSteps n (fun _ _ r δ κ X => Q r δ κ X) := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h
  exact h

private theorem grid_uniform (n : ℕ) (Cl : StepClass) :
    ForDiskSteps n Cl fun _ _ _ _ _ X => X.g.IsLawful := by
  refine ⟨0, 0, 0, fun L _ σ a => ⟨1, le_rfl, fun W _ =>
    ⟨1, le_rfl, fun Kc _ => ⟨1, le_rfl, fun P _ =>
    ⟨0, fun H _ k _ X₀ hX₀ => ?_⟩⟩⟩⟩⟩
  intro 𝕜 _ G G' _ _ X r δ κ hX _
  subst X₀
  obtain ⟨_, _, _, _, hO, _⟩ := hX₀.kernels
  exact hO.grid.lawful

/-- The old singleton family is regular locally, without the cluster-series bound. -/
theorem singletonLocal (hS : LargeStep.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hc : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ r _ _ X => X.smoothSingles.IsLocal X.T' r X.u' := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨C, p, _, hMove⟩ := MovedLong.proof_of CountRawTail.scaleInput n Cl hn hc
  have h₁ := ForDiskSteps.and hn2 (WeightLocal.proof_of hS n Cl hn hc)
    (WeightInvariant.proof n Cl hn hc) (plain_mono n _) (plain_mono n _)
  have h₂ := ForDiskSteps.and hn2 (SmoothSingles.proof n Cl hn hc) hMove
    (plain_mono n _) (plain_mono n _)
  have h₃ := ForDiskSteps.and hn2 h₁ h₂ (plain_mono n _) (plain_mono n _)
  have h := ForDiskSteps.and hn2 h₃ (grid_uniform n Cl) (plain_mono n _) (plain_mono n _)
  refine Uniformly.step hS hn h id id (fun _ _ => 1) (fun _ K => K) (fun _ _ h => h) ?_
  intro m K X₀ hK hLg h 𝕜 _ G G' _ _ X r δ κ hX hReg
  obtain ⟨⟨⟨hL, hI⟩, hEq, hMove⟩, hg⟩ := h 𝕜 G G' X r δ κ hX hReg
  subst X₀
  have hu : 0 < X.u' := hLg.ratioU.1.trans_le hLg.ratioU.2.1
  refine ⟨?_, singleton_dep X hL, singleton_inv X (fun C => (hI C).2.1), ?_⟩
  · intro Y P E hne
    obtain ⟨V, hV⟩ := Function.ne_iff.mp hne
    by_cases hgood : ∀ f ∈ E, ‖X.T'.diff V f‖ < 4 * X.u'
    · exact singleton_support X hg hReg.coarse hReg.smooth Y P E V
        (hEq Y P E V hgood) hV
    · exact (hV (outside_zero X Y P E V hgood)).elim
  · intro Y P E V hV m A
    apply singleton_smooth X hReg.smooth _ Y P E (hEq Y P E) hu V hV m A
    intro x Q B f N hf V hV m A
    exact (hMove x Q B f N hf).2.1 V hV m A

/-- The low list is the difference of the full and high lists, whose locality is in ExpLog. -/
theorem backgroundLocal (hE : ExpLogDisk.Stmt) (hS : LargeStep.Stmt) (n : ℕ)
    (Cl : StepClass) (hn : 3 ≤ n) (hc : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ r _ _ X =>
      X.lowOut.IsLocal X.T' r X.u' ∧ X.smoothSingles.IsLocal X.T' r X.u' := by
  have hn2 : 2 ≤ n := by omega
  have hLow : ForDiskSteps n Cl fun _ _ r _ _ X => X.lowOut.IsLocal X.T' r X.u' := by
    refine Uniformly.mono hn2 (hE n Cl 0 hn hc le_rfl) ?_
    intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hReg
    have h := h 𝕜 G G' X r δ κ hX hReg
    have he : X.lowOut = X.smoothOut - X.highOut := by
      funext o P E V
      rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h.2.2.1]
      abel
    change X.lowOut.IsLocal X.T' r X.u'
    rw [he]
    exact local_sub ((TermFamily.isRegular_iff _).mp h.1).2.1
      ((TermFamily.isRegular_iff _).mp h.2.1).2.1
  exact ForDiskSteps.and hn2 hLow (singletonLocal hS n Cl hn hc)
    (plain_mono n _) (plain_mono n _)

end SigmaModel.RawError
