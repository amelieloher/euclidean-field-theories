module

public import SigmaModel.Statements.Ends.Selection

/-!
# u.cpt.mass-fill, u.cpt.ordinary-replace (P2:L1651–1700)
Assembly of the two searches with a single sparse threshold and common
smallness parameters. Square centres compose even when the squares wrap.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

private theorem ends_ball_self {R : ℕ} (x : Site R R) (k : ℕ) : x ∈ ball x k := by
  unfold ball square
  refine Finset.mem_image.mpr ⟨(k,k), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · simp

private theorem ends_ball_add {R : ℕ} {x y z : Site R R} {a b : ℕ}
    (hy : y ∈ ball x a) (hz : z ∈ ball y b) : z ∈ ball x (a+b) := by
  unfold ball square at *
  obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨i',j'⟩, hi'j', rfl⟩ := Finset.mem_image.mp hz
  simp only [Finset.mem_product, Finset.mem_range] at hij hi'j'
  refine Finset.mem_image.mpr ⟨(i+i',j+j'), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · ext <;> simp <;> ring

theorem compactReplacementChoicesAssembly
    (hmass : CompactMassFill.Stmt) (hordinary : CompactOrdinaryReplace.Stmt) :
    CompactReplacementChoices.Stmt := by
  intro M hM hfill hreplace cstar Cstar csp hcstar hCstar hcsp
  obtain ⟨ε, hε, hord⟩ := hordinary M hM hreplace cstar Cstar csp hcstar hCstar hcsp
  refine ⟨ε, hε, ?_⟩
  intro π Cw hCw
  obtain ⟨Mstar, hMstar, hmass⟩ := hmass M hM hfill π
  refine ⟨Mstar, hMstar, ?_⟩
  intro C cr agr hC hcr hagr
  obtain ⟨τm, hτm, hτm1, hmass⟩ := hmass C cr cstar Cstar csp agr hC hcr hcstar hCstar hcsp hagr
  obtain ⟨τo, hτo, _, hord⟩ := hord Mstar Cw hMstar hCw C cr agr hC hcr hagr
  refine ⟨min τm τo, lt_min hτm hτo, (min_le_left _ _).trans_lt hτm1, ?_⟩
  intro ζ τ hζ hζ1 hτ hτmin
  have hτm' := hτmin.trans (min_le_left _ _)
  have hτo' := hτmin.trans (min_le_right _ _)
  obtain ⟨T₀, hT₀, hsmall, hord⟩ := hord ζ τ hζ hζ1 hτ hτo'
  refine ⟨T₀, hT₀, hsmall, ?_⟩
  intro T hT hTle
  have hsmallT : M*(8*T) ^ (1/p) < τ/16 := by
    apply lt_of_le_of_lt _ hsmall
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num [p])
  obtain ⟨ωm, hωm, hωm1, hmass⟩ := hmass ζ τ hζ hζ1 hτ hτm' T hT hsmallT
  obtain ⟨ωo, hωo, _, hord⟩ := hord T hT hTle
  refine ⟨min ωm ωo, lt_min hωm hωo, (min_le_left _ _).trans_lt hωm1, ?_⟩
  intro ω hω hωmin
  dsimp only
  have hl : 2 ≤ ⌊1 / ω⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ hω]
    have h := hωmin.trans_lt ((min_le_left _ _).trans_lt hωm1)
    norm_num
    linarith
  obtain ⟨km, hkm, hmass⟩ := hmass ω hω (hωmin.trans (min_le_left _ _))
  change 3 * ⌊1 / ω⌋₊ ≤ km at hkm
  have hord := hord ω hω (hωmin.trans (min_le_right _ _))
  intro A hA D
  obtain ⟨δm, hδm, hδm1, hmass⟩ := hmass A hA D
  obtain ⟨δo, hδo, _, hord⟩ := hord A hA D
  refine ⟨min δm δo, lt_min hδm hδo, (min_le_left _ _).trans hδm1, ?_⟩
  intro d hd hπ hζd hτd hTd hωd hδ
  obtain ⟨ko, hko, hord⟩ := hord d.δ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hδ.trans (min_le_right _ _))
  refine ⟨ko+km, by omega, ?_⟩
  intro s₀ R inst hs₀ hside hR U K Kbar hreg hhess hmatch hquad hbar hdef htrans
  have hmass := hmass d hd hπ hζd hτd hTd hωd (hδ.trans (min_le_left _ _))
    s₀ R hs₀ hside (by omega) U K hreg hhess hquad hmatch
  intro q hq
  have hq' : Ecut ω q ≤ 6*T := by simpa [hωd, hTd] using hq
  have hfillAt := hmass q hq'
  constructor
  · intro x hx
    have hx' : 3*T < weightedEnergy ω q x := by simpa [hωd, hTd] using hx
    obtain ⟨y, hy, m, hmlo, hmhi, q', hq', _, hbal⟩ := hfillAt x (Or.inl hx')
    change 2 * ⌊1 / ω⌋₊ ≤ m at hmlo
    change m ≤ 3 * ⌊1 / ω⌋₊ at hmhi
    exact ⟨y, ends_ball_add (ends_ball_self x ko) hy, m-1, by omega, q', hq',
      by omega, hbal⟩
  · intro e x hx he
    let P : Problem R := ⟨d,U,K,Kbar,s₀,q,x,e,hx⟩
    have hPquad : P.Quadratic cstar Cstar csp ε := ⟨hquad,hbar,hdef,htrans⟩
    have hPreg : P.Regular C cr agr := by
      exact ⟨by simpa [P, hτd] using hreg, hhess, by simpa [P, hτd] using hmatch⟩
    have hresult := hord R (by omega) P hd hζd hτd hTd hωd rfl hPquad hPreg
      hside hs₀ hq' he
    rcases hresult with ⟨z, hz, hseed⟩ | ⟨y, hy, r, hr, q', hcan, htest⟩
    · obtain ⟨y, hy, m, hmlo, hmhi, q', hcan, _, hbal⟩ := hfillAt z (Or.inr hseed)
      change 2 * ⌊1 / ω⌋₊ ≤ m at hmlo
      change m ≤ 3 * ⌊1 / ω⌋₊ at hmhi
      exact ⟨y, ends_ball_add hz hy, m-1, by omega, q', hcan,
        Or.inl ⟨by omega, hbal⟩⟩
    · exact ⟨y, ends_ball_add hy (ends_ball_self y km), r, by omega, q', hcan,
        Or.inr (by simpa [P, hTd] using htest)⟩

end SigmaModel
