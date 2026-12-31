module

public import SigmaModel.Statements.Step.RawErrorAssembly
public import SigmaModel.Proofs.Step.RawError.Singletons
public import SigmaModel.Proofs.Step.RawAway.Nominal
public import SigmaModel.Proofs.Step.RawAway.Bounds

/-! Away-key budget from the local low list and the nominal tail, L2081–L2092, L2114.
The folding and budget combination follow RawAway/Proof.lean in this repository. -/

public section

namespace SigmaModel.RawError

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r M : ℕ}
  {T : Periods G} {u s A B : ℝ} {F H : TermFamily 𝕜 n G}

private theorem away_sub : (F - H).away T M = F.away T M - H.away T M := by
  classical
  funext o P E V
  by_cases hin : P ⊆ T.ball M o ∧ E ⊆ T.bondsIn (T.ball M o) <;>
    simp [TermFamily.away, hin]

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

/-- ExpLog and the singleton smoothness suffice to add the two away-key bounds. -/
theorem rawAwayFromLog (hE : ExpLogDisk.Stmt) : RawAwayBounds.Stmt := by
  intro hLow hNom hI hS _hGather hFold hReg n Cl s hn hc hs
  have hn2 : 2 ≤ n := by omega
  have h₁ := ForDiskSteps.and hn2 (hLow n Cl s hn hc hs) (backgroundLocal hE hS n Cl hn hc)
    ?_ ?_
  rotate_left
  · intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hX hReg hm hK hKK h
    exact h.mono (hX.error_le hm (by linarith) hKK (by positivity))
  · intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h
    exact h
  have h₂ := Uniformly.and hn2 (RawAway.nominalTail hNom hI hS n Cl s hn hc hs)
    (hReg n Cl s hn hc hs) ?_ ?_
  rotate_left
  · intro m m' K K' X hx hm hK hKK h 𝕜 _ D e v hf
    exact (h 𝕜 D e v hf).mono (hx.error_le hm (by linarith) hKK (by positivity))
  · intro m m' K K' X hx hm hK hKK h 𝕜 _ D e v hf
    exact (h 𝕜 D e v hf).mono (hx.error_le hm (by linarith) hKK (by positivity))
  have h := Uniformly.and hn2 h₁ h₂ ?_ ?_
  rotate_left
  · intro m m' K K' X₀ hx hm hK hKK hh 𝕜 _ G G' _ _ X r δ κ hX hR
    obtain ⟨hb, hl, hS⟩ := hh 𝕜 G G' X r δ κ hX (hR.mono hKK)
    subst hX
    exact ⟨hb.mono (hx.error_le hm (by linarith) hKK (by positivity)), hl, hS⟩
  · intro m m' K K' X hx hm hK hKK ⟨ht, hr⟩
    exact ⟨fun 𝕜 _ D e v hf => (ht 𝕜 D e v hf).mono
      (hx.error_le hm (by linarith) hKK (by positivity)),
      fun 𝕜 _ D e v hf => (hr 𝕜 D e v hf).mono
        (hx.error_le hm (by linarith) hKK (by positivity))⟩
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
    ((local_sub hls hss).away (M := X.M')).smooth
    (fun Y P E q hq j Z => (hh.smooth Y P E q hq j Z).of_le ?_)).mono ?_
  · exact_mod_cast horder
  · ring_nf
    exact le_rfl

end SigmaModel.RawError
