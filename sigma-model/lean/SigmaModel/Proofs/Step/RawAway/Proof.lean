module

public import SigmaModel.Statements.Step.RawErrorAssembly
public import SigmaModel.Proofs.Step.RawAway.Bounds
public import SigmaModel.Proofs.Step.RawAway.Nominal
public import SigmaModel.Proofs.Step.RawAway.Smooth

/-! RawAwayBounds, the complementary raw error estimate
(l.step.restore/low, L2008–L2010, L2081–L2092, L2114). -/

public section

namespace SigmaModel.RawAway

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r M : ℕ}
  {T : Periods G} {u s A B : ℝ} {F H : TermFamily 𝕜 n G}

private theorem away_sub :
    (F - H).away T M = F.away T M - H.away T M := by
  classical
  funext o P E V
  by_cases hin : P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o) <;>
    simp [TermFamily.away, hin]

private theorem low_smooth (hf : F.IsLocal T r u) (hh : H.IsLocal T r u) :
    ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (Z : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => (F - H).away T M o P E (rotateSpins Z z q)) 0 := by
  intro o P E q hq m Z
  rw [away_sub]
  exact ((hf.away (M := M)).smooth o P E q hq m Z).sub
    ((hh.away (M := M)).smooth o P E q hq m Z)

private theorem fold_tail [Nonempty (Sph n)] (hFold : FoldTermBound.Stmt)
    {F : TermFamily 𝕜 n Lattice} (hu : 0 < u) (hs : 0 ≤ s)
    (hf : F.IsRegular Periods.plane 8 M u s A)
    (ht : (F.away Periods.plane M).NormLe Periods.plane 8 M u s B) :
    ((T.foldTerms F).away T M).IsRegular T 8 M u s B := by
  have hl := (TermFamily.isRegular_iff _).mp hf
  have htReg : (F.away Periods.plane M).IsRegular Periods.plane 8 M u s B :=
    (TermFamily.isRegular_iff _).mpr ⟨hl.1, hl.2.1.away, ht⟩
  have hft := (hFold 𝕜 n G T 8 M u s B _ hu hs htReg).1
  rw [TermFamily.away_foldTerms]
  have h := (TermFamily.isRegular_iff _).mp hft
  exact (TermFamily.isRegular_iff _).mpr ⟨h.1, h.2.1.away, TermFamily.normLe_away h.2.2⟩

private theorem lowMono (n : ℕ) (s : ℝ) :
    IsMonotoneBound (Stepwise true n fun m K r _ _ X =>
      ((X.lowOut - X.smoothSingles).away X.T' X.M').NormLe
        X.T' r X.M' X.u' s (K * X.eps ^ 6 * X.big ^ m)) := by
  intro m m' K K' X₀ hnorm hm hK hKK h 𝕜 _ G G' _ _ X r δ κ hX hR
  have hb := h 𝕜 G G' X r δ κ hX (hR.mono hKK)
  subst hX
  exact hb.mono (hnorm.error_le hm (by linarith) hKK (by positivity))

/-- Combine the low-order bound and the smoothness needed for adding the tail jets. -/
private theorem lowBounds (hS : LargeStep.Stmt) (hL : SelectionsLocal.Stmt)
    (hB : SelectionBound.Stmt) (hLow : LowAway.Stmt)
    (n : ℕ) (Cl : StepClass) (s : ℝ) (hn : 3 ≤ n) (hc : Cl.IsValid) (hs : 0 ≤ s) :
    ForDiskSteps n Cl fun m K r _ _ X =>
      ((X.lowOut - X.smoothSingles).away X.T' X.M').NormLe
        X.T' r X.M' X.u' s (K * X.eps ^ 6 * X.big ^ m) ∧
      X.lowOut.IsLocal X.T' r X.u' ∧ X.smoothSingles.IsLocal X.T' r X.u' := by
  have hn2 : 2 ≤ n := by omega
  have h := (hLow n Cl s hn hc hs).and hn2 (backgroundSmooth hS hL hB n Cl hn hc)
    (lowMono n s) ?_
  rotate_left
  · intro m m' K K' X₀ _ _ _ hK hh 𝕜 _ G G' _ _ X r δ κ hX hR
    exact hh 𝕜 G G' X r δ κ hX (hR.mono hK)
  exact h.mono hn2 fun _ _ _ _ _ ⟨h₁, h₂⟩ 𝕜 _ G G' _ _ X r δ κ hX hR => by
    have hh := h₂ 𝕜 G G' X r δ κ hX hR
    exact ⟨h₁ 𝕜 G G' X r δ κ hX hR, hh _, hh _⟩

private theorem nominalRegMono (n : ℕ) (s : ℝ) :
    IsMonotoneBound fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (e v : Amb n) (hf : IsFrame e v),
        ((X.restoration D hf).nominal (X.drop n : 𝕜) (X.increment n : 𝕜)).IsRegular
          Periods.plane 8 X.M' X.u' s (K * X.eps ^ 2 * X.big ^ m) := by
  intro m m' K K' X hx hm hK hKK h 𝕜 _ D e v hf
  exact (h 𝕜 D e v hf).mono (hx.error_le hm (by linarith) hKK (by positivity))

private theorem nominalTailMono (n : ℕ) (s : ℝ) :
    IsMonotoneBound fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (e v : Amb n) (hf : IsFrame e v),
        (((X.restoration D hf).nominal (X.drop n : 𝕜) (X.increment n : 𝕜)).away
          Periods.plane X.M').NormLe Periods.plane 8 X.M' X.u' s
            (K * X.eps ^ 6 * X.big ^ m) := by
  intro m m' K K' X hx hm hK hKK h 𝕜 _ D e v hf
  exact (h 𝕜 D e v hf).mono (hx.error_le hm (by linarith) hKK (by positivity))

end SigmaModel.RawAway

namespace SigmaModel

open RawAway

theorem RawAwayBounds.proof_of (hL : SelectionsLocal.Stmt) (hB : SelectionBound.Stmt) :
    RawAwayBounds.Stmt := by
  intro hLow hNom hI hS _hGather hFold hReg n Cl s hn hc hs
  have hn2 : 2 ≤ n := by omega
  have h₁ := lowBounds hS hL hB hLow n Cl s hn hc hs
  have h₂ := (nominalTail hNom hI hS n Cl s hn hc hs).and hn2
    (hReg n Cl s hn hc hs) (nominalTailMono n s) (nominalRegMono n s)
  have h := h₁.and hn2 h₂ ?_ ?_
  rotate_left
  · intro m m' K K' X₀ hx hm hK hKK hh 𝕜 _ G G' _ _ X r δ κ hX hR
    obtain ⟨hb, hl, hS⟩ := hh 𝕜 G G' X r δ κ hX (hR.mono hKK)
    subst hX
    exact ⟨hb.mono (hx.error_le hm (by linarith) hKK (by positivity)), hl, hS⟩
  · intro m m' K K' X hx hm hK hKK ⟨ht, hr⟩
    exact ⟨nominalTailMono n s m m' K K' X hx hm hK hKK ht,
      nominalRegMono n s m m' K K' X hx hm hK hKK hr⟩
  refine Uniformly.step hS hn h id id (fun _ _ => 1) (fun _ K => 2 * K)
    (fun _ K hK => by linarith) ?_
  rintro m K X₀ hK hLg ⟨hlo, hnom⟩ 𝕜 _ G G' _ _ D X r δ κ w hO e v hf
  let : Nonempty (Sph n) := ⟨⟨e, by simpa using hf.norm_e⟩⟩
  have hu : 0 < X₀.u' := hLg.ratioU.1.trans_le hLg.ratioU.2.1
  have hKK : K ≤ 2 * K := by linarith
  obtain ⟨hl, hls, hss⟩ := hlo 𝕜 G G' X r δ κ hO.data (hO.regular.mono hKK)
  have ht := hnom.1 𝕜 D e v hf
  have hr := hnom.2 𝕜 D e v hf
  have hh := fold_tail (T := X.T') hFold hu hs hr ht
  have horder : r ≤ 8 := hO.regular.order
  have hdata := hO.data
  subst X₀
  dsimp only
  rw [away_sub]
  refine (hl.sub_of_smooth (TermFamily.NormLe.of_order hh.bound horder hu.le)
    (low_smooth hls hss) (fun Y P E q hq j Z => (hh.smooth Y P E q hq j Z).of_le ?_)).mono ?_
  · exact_mod_cast horder
  · ring_nf
    exact le_rfl

end SigmaModel
