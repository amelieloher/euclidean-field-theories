module

public import SigmaModel.Statements.Replace.Spread
public import SigmaModel.Statements.Replace.Replacement

/-!
# l.cpt.replace assembly (P2:L1267–1273, L1400–1457)
The reusable spread estimate and logarithmic inward iteration meet at
radius 8/u. All smallness thresholds are combined by finite minima.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

theorem compactReplaceFillAt_mono {C M : ℝ} (hCM : C ≤ M)
    (h : CompactReplaceFillAt C) : CompactReplaceFillAt M := by
  intro R inst m hm hs x q
  obtain ⟨v, hfix, hmax, hp⟩ := h R m hm hs x q
  refine ⟨v, hfix, ?_, ?_⟩
  · intro B hB hbd e he
    exact (hmax B hB hbd e he).trans (mul_le_mul_of_nonneg_right hCM hB)
  · intro j hj
    have hS : 0 ≤ boundaryPower q x m j := by
      unfold boundaryPower chord
      exact Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    have hfactor : 0 ≤ min (m * boundaryPower q x m j)
        ((m : ℝ)^(1/j) * boundaryPower q x m j ^ (1-1/j)) :=
      le_min (by positivity) (by positivity)
    exact (hp j hj).trans (mul_le_mul_of_nonneg_right hCM hfactor)

/-- The same absolute M works for the standalone filling needed in L1669. -/
theorem compactReplacementWithFill
    (hfill : CompactReplaceFill.Stmt)
    (hspread : CompactReplacementSpread.Stmt)
    (hsite : CompactReplaceSingleSite.Stmt)
    (hannular : CompactReplacementAnnular.Stmt)
    (hupper : CompactReplacementUpper.Stmt) :
    ∃ M : ℝ, 10 < M ∧ CompactReplaceFillAt (M/4) ∧ CompactReplacementAt M := by
  obtain ⟨Bfill, hBfill, hfill⟩ := hfill
  let M := 4*Bfill+11
  have hM : 10 < M := by dsimp [M]; linarith
  have hfill' : CompactReplaceFillAt (M/4) :=
    compactReplaceFillAt_mono (by dsimp [M]; linarith) hfill
  have hannular := hannular M hM hfill'
  refine ⟨M, hM, hfill', ?_⟩
  intro c C rate hc hC hrate
  obtain ⟨C₀, hC₀, hannular⟩ := hannular c C rate hc hC hrate
  obtain ⟨r, hr, hr1, _, hupper⟩ := hupper C₀ hC₀
  have hlog : 0 < Real.log (1/r) / (4*Real.log 4) := by
    apply div_pos
    · apply Real.log_pos
      exact (lt_div_iff₀ hr).2 (by simpa using hr1)
    · positivity
  let α := min (1/4 : ℝ) (Real.log (1/r)/(4*Real.log 4)) / 4
  have hα : 0 < α := div_pos (lt_min (by norm_num) hlog) (by norm_num)
  have hα1 : 2*α < 1/4 := by
    have h := min_le_left (1/4 : ℝ) (Real.log (1/r)/(4*Real.log 4))
    dsimp [α]
    linarith
  have hα2 : 2*α < Real.log (1/r)/(4*Real.log 4) := by
    have h := min_le_right (1/4 : ℝ) (Real.log (1/r)/(4*Real.log 4))
    dsimp [α]
    linarith
  obtain ⟨k, m, l₀, ε, hk, hm, hl₀, hε, hspread⟩ :=
    hspread c C rate hc hC hrate α hα (by linarith)
  refine ⟨C₀, r, α, hC₀, hr, hr1, hα, hα1, hα2, k, m, l₀, ε, hk, hm, hl₀, hε, ?_⟩
  intro CL cr agr hCL hcr hagr
  obtain ⟨τs, us, hτs, hus, hus1, hspread⟩ := hspread CL cr agr hCL hcr hagr
  obtain ⟨τa, hτa, hτa1, hannular⟩ := hannular CL cr agr hCL hcr hagr
  refine ⟨min τs τa, lt_min hτs hτa, (min_le_right _ _).trans_lt hτa1, ?_⟩
  intro ζ τ hζ hζ1 hτ hτmin
  have hτs' := hτmin.trans (min_le_left τs τa)
  have hτa' := hτmin.trans (min_le_right τs τa)
  obtain ⟨B, ua, hB, hua, hua1, hannular⟩ := hannular ζ τ hζ hζ1 hτ hτa'
  obtain ⟨ui, δi, hui, hδi, hsite⟩ :=
    hsite M hM CL cr agr hCL hcr hagr ζ τ hζ hζ1 hτ (hτa'.trans_lt hτa1)
  obtain ⟨uu, huu, huu1, hupper⟩ := hupper α hα hα1 hα2 B hB
  let u₀ := min (min us ua) (min ui uu)
  have hu₀ : 0 < u₀ := lt_min (lt_min hus hua) (lt_min hui huu)
  have hu₀s : u₀ ≤ us := (min_le_left _ _).trans (min_le_left _ _)
  have hu₀a : u₀ ≤ ua := (min_le_left _ _).trans (min_le_right _ _)
  have hu₀i : u₀ ≤ ui := (min_le_right _ _).trans (min_le_left _ _)
  have hu₀u : u₀ ≤ uu := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u₀, hu₀, hu₀s.trans hus1, ?_⟩
  intro A hA D
  obtain ⟨δa, hδa, hannular⟩ := hannular A hA D
  refine ⟨min δa δi, lt_min hδa hδi, ?_⟩
  intro R inst P hquad hreg hlocal hPζ hPτ hu hδ hs₀
  by_contra hbad
  have hstationary : P.Stationary := by
    by_contra hs
    obtain ⟨y, _, q', _, hchart, hdrop, _, _, houtside, hchords⟩ :=
      hsite R P hreg hlocal hPζ hPτ (hu.trans hu₀i)
        (hδ.trans (min_le_right δa δi)) hs
    apply hbad
    exact ⟨q', houtside, by simpa [hPτ] using hchart, hdrop, hchords⟩
  have hlower := hspread R P hquad hreg hlocal
    (by simpa [hPτ] using hτs') (hu.trans hu₀s) hstationary
  have hrec := hannular R P hquad.1 hreg hlocal hPζ hPτ (hu.trans hu₀a)
    (hδ.trans (min_le_left δa δi)) hs₀ hbad
  exact (not_lt_of_ge (hupper R P hlocal (hu.trans hu₀u) hrec)) hlower

theorem compactReplacementAssembly
    (hfill : CompactReplaceFill.Stmt)
    (hspread : CompactReplacementSpread.Stmt)
    (hsite : CompactReplaceSingleSite.Stmt)
    (hannular : CompactReplacementAnnular.Stmt)
    (hupper : CompactReplacementUpper.Stmt) : CompactReplacement.Stmt := by
  obtain ⟨M, hM, _, hreplace⟩ :=
    compactReplacementWithFill hfill hspread hsite hannular hupper
  exact ⟨M, hM, hreplace⟩

end SigmaModel
