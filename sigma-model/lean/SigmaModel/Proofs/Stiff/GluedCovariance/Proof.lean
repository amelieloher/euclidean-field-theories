module

public import SigmaModel.Statements.Stiff.GridParts
public import SigmaModel.Proofs.Stiff.DiskCovariance.Proof
public import SigmaModel.Proofs.Stiff.GraphGrowth.Proof
public import SigmaModel.Proofs.Stiff.GluedCovariance.Potential
public import SigmaModel.Proofs.Stiff.GluedCovariance.Graph
public import SigmaModel.Proofs.Stiff.GluedCovariance.Reindex
public import SigmaModel.Proofs.Stiff.GluedCovariance.SiteTerm

/-!
# `GluedCovariance` from `CentreDiskExtension` (P2:L2784–2798, e.clk.disk)

Each endpoint potential of each grid is, on the product of disks, a smooth convex potential on the
common graph: the centre extension on the sites of its grid and a unit quadratic well elsewhere.
Mixtures of the four keep the convexity and the Hessian moment in the graph distance. The smoothed
walls add convex terms with diagonal Hessian blocks, so `DiskCovariance` applies with no fixed
site. The decay rate comes from the modulus `L⁻²` and the Hessian range `L`.
-/

public section

namespace SigmaModel

namespace GluedCovariance

open MeasureTheory Finset SigmaModel.Compact SigmaModel.Stiff

/-- One endpoint on one grid, as a potential on a larger set of sites. -/
private theorem endpoint {S : Type} [Fintype S] [DecidableEq S] [PseudoMetricSpace S] {d : ℕ}
    {cstar Cstar L : ℝ} (hc : 0 < cstar) (hC : 0 ≤ Cstar) (hL : 1 ≤ L)
    (g : Grid) (hgL : (g.L : ℝ) = L) (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X)
    (hpot : EuclidPotential (centreExtension D V E) (cstar / L^2))
    (hrange : ConditionalRange cstar Cstar (centreExtension D V E))
    {σ : ℝ} (hagree : ∀ z ∈ diskDomain σ,
      centreExtension D V E z = diskBase D V E (Function.Embedding.refl g.X) z)
    (j : g.X ↪ S) (hdist : ∀ x y, dist (j x) (j y) ≤ siteDist x y) :
    ∃ (G : EuclidCoords S d → ℝ) (B : S → S → ℝ),
      BlockPotential G (min cstar 1 / L^2) B ∧
      (∀ x, ∑ y, dist x y ^ 2 * Real.exp (cstar / L * dist x y) * B x y ≤ Cstar) ∧
      ∀ z ∈ diskDomain σ, G z = diskBase D V E j z := by
  obtain ⟨H, hH, hb, hm⟩ := hrange
  have hL0 : 0 < L := one_pos.trans_le hL
  have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
  refine ⟨extendPot j (centreExtension D V E), extendKernel j H, ?_, ?_, ?_⟩
  · refine ((BlockPotential.of_euclid hpot hH hb).extend j j.injective).mono (le_min ?_ ?_)
    · exact div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    · rw [div_le_one (by positivity)]
      exact (min_le_right _ _).trans hL2
  · refine extendKernel_moment j j.injective (fun x y => (hH x y).1)
      (fun x y => dist x y ^ 2 * Real.exp (cstar / L * dist x y))
      (fun x y => (siteDist x y : ℝ) ^ 2 * Real.exp (cstar * siteDist x y / g.L))
      (fun x => by simp) (fun x y => ?_) hC (fun x => ?_)
    · refine mul_le_mul (pow_le_pow_left₀ dist_nonneg (hdist x y) 2) ?_ (Real.exp_pos _).le
        (sq_nonneg _)
      rw [Real.exp_le_exp, hgL, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (hdist x y) (div_nonneg hc.le hL0.le)
    · refine le_of_eq_of_le (sum_congr rfl fun y _ => ?_) (hm x)
      ring
  · intro z hz
    have hz' : pullL j z ∈ diskDomain σ := fun x => hz (j x)
    rw [diskBase_eq_extend D V E j z]
    unfold extendPot
    rw [hagree _ hz']

/-- The covariance bound for a mixture of four convex potentials with all sites free. -/
private theorem mixture {ι : Type} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] {d : ℕ}
    {tests : Tests} (ht : tests.Valid) (hρ : diskRadius tests.σ < 1/4) (hσ : tests.σ < 1/10)
    {b γ a M : ℝ} (hb : 0 < b) (hγ : 0 < γ) (ha : 0 < a) (hM : 0 ≤ M)
    (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2)
    (G : Bool → Bool → EuclidCoords ι d → ℝ) (B : Bool → Bool → ι → ι → ℝ)
    (hG : ∀ t gr, BlockPotential (G t gr) γ (B t gr))
    (hm : ∀ t gr x, ∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * B t gr x y ≤ M)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let S := (univ : Finset ι)
    let W := fun z : EuclidCoords S d =>
      diskMix (fun t gr w => G t gr (reindexL (Equiv.subtypeUnivEquiv mem_univ).symm w)) u v z +
        ∑ x, diskSite tests b (euclidSite z x)
    IsProbabilityMeasure (diskLaw tests.σ b W) ∧
    ∀ f h : EuclidCoords S d → ℝ, Measurable f → Measurable h →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (diskDomain tests.σ) →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) h (diskDomain tests.σ) →
      (∃ C : ℝ, ∀ z ∈ diskDomain tests.σ, |f z|+|h z| ≤ C ∧
        ∀ x, ‖euclidSite (euclidGrad f z) x‖+‖euclidSite (euclidGrad h z) x‖ ≤ C) →
      b * |euclidCov (diskLaw tests.σ b W) f h| ≤
        ∑ x, ∑ y, euclidKernel γ a M x y *
          euclidLp (diskLaw tests.σ b W) 2 (fun z => euclidSite (euclidGrad f z) x) *
          euclidLp (diskLaw tests.σ b W) 2 (fun z => euclidSite (euclidGrad h z) y) := by
  intro S W
  set e : S ≃ ι := Equiv.subtypeUnivEquiv mem_univ with he
  -- The four potentials in the labels of all sites of `univ`.
  set F : EuclidCoords S d → ℝ :=
    diskMix (fun t gr w => G t gr (reindexL e.symm w)) u v with hF
  set B' : Bool → Bool → S → S → ℝ := fun t gr x y => B t gr (e x) (e y) with hBdef
  have hB' : ∀ t gr, BlockPotential (fun w : EuclidCoords S d => G t gr (reindexL e.symm w)) γ
      (B' t gr) := fun t gr => (hG t gr).relabel e
  have hm' : ∀ t gr x, ∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * B' t gr x y ≤ M :=
    fun t gr x => le_of_eq_of_le (Fintype.sum_equiv e _ _ fun _ => rfl) (hm t gr (e x))
  have h00 : 0 ≤ (1-u)*(1-v) := mul_nonneg (by linarith) (by linarith)
  have h10 : 0 ≤ u*(1-v) := mul_nonneg hu0 (by linarith)
  have h01 : 0 ≤ (1-u)*v := mul_nonneg (by linarith) hv0
  have h11 : 0 ≤ u*v := mul_nonneg hu0 hv0
  set Bm : S → S → ℝ := fun x y => (1-u)*(1-v)*B' false false x y + u*(1-v)*B' true false x y +
    (1-u)*v*B' false true x y + u*v*B' true true x y with hBm
  have hFp : BlockPotential F γ Bm := by
    have h := ((((hB' false false).const_mul h00).add ((hB' true false).const_mul h10)).add
      ((hB' false true).const_mul h01)).add ((hB' true true).const_mul h11)
    exact h.mono (le_of_eq (by ring))
  have hFm : ∀ x, ∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * Bm x y ≤ M := by
    intro x
    have e1 : ∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * Bm x y =
        (1-u)*(1-v) * (∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * B' false false x y) +
        u*(1-v) * (∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * B' true false x y) +
        (1-u)*v * (∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * B' false true x y) +
        u*v * (∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * B' true true x y) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      simp only [hBm]
      ring
    rw [e1]
    refine (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hm' false false x) h00)
      (mul_le_mul_of_nonneg_left (hm' true false x) h10))
      (mul_le_mul_of_nonneg_left (hm' false true x) h01))
      (mul_le_mul_of_nonneg_left (hm' true true x) h11)).trans_eq ?_
    ring
  -- The smoothed walls.
  have hwall : ∀ N : ℕ, EuclidPotential (fun z : EuclidCoords S d => F z +
        ∑ x, (penExtension tests penCut (radialChord radial (euclidSite z x) 0) +
          wallApprox tests wallCut N (radialChord radial (euclidSite z x) 0) / b)) γ ∧
      ∃ K : S → S → ℝ, EuclidRange (fun z : EuclidCoords S d => F z +
        ∑ x, (penExtension tests penCut (radialChord radial (euclidSite z x) 0) +
          wallApprox tests wallCut N (radialChord radial (euclidSite z x) 0) / b)) K a M := by
    intro N
    obtain ⟨hφt, hφc, κ, hκ, hφb⟩ := smoothedSite (d := d) ht hb radial penCut wallCut N
    have hs := blockPotential_siteSum (ι := S) hφt hφc hκ hφb
    have hW := hFp.add hs
    rw [add_zero] at hW
    refine ⟨hW.euclidPotential hγ, _, hW.euclidRange ha hM fun x => ?_⟩
    refine le_of_eq_of_le (sum_congr rfl fun y _ => ?_) (hFm x)
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]
  -- The covariance bound of the disk law.
  set Gι : EuclidCoords ι d → ℝ := fun z => F (reindexL e z) with hGι
  have hput : ∀ z : EuclidCoords S d, Gι (fun c : EuclidCoord ι d =>
      if h : c.1 ∈ S then z (⟨c.1, h⟩, c.2) else (0 : EuclidCoords ι d) c) = F z := by
    intro z
    refine congrArg F (funext fun c => ?_)
    rw [reindexL_apply]
    exact dite_eq_left (mem_univ _)
  have key := DiskCovariance.proof ι d tests ht hρ hσ b γ a M hb hγ ha hM radial penCut wallCut
    Gι S 0 (fun x hx => absurd (mem_univ x) hx)
  simp only [hput] at key
  obtain ⟨_, _, hprob, hcov⟩ := key hwall
  exact ⟨hprob, hcov⟩

private theorem diskRadius_lt {σ : ℝ} (h0 : 0 ≤ σ) (h : σ < 1/100) : diskRadius σ < 1/4 := by
  have h1 : diskRadius σ ≤ 2 * σ := by
    unfold diskRadius
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (σ ^ 2)]
  linarith

end GluedCovariance

open GluedCovariance MeasureTheory Finset SigmaModel.Compact SigmaModel.Stiff

/-- P2:L2784–2798, e.clk.disk, given the extension of the endpoints in centre coordinates. -/
theorem GluedCovariance.proof_of (hext : CentreDiskExtension.Stmt) : GluedCovariance.Stmt := by
  intro d hd φ _ c B a vh hc hB ha hvh trunc
  obtain ⟨cstar, Cstar, hcs, hCs, H1⟩ := hext d hd c B a vh hc hB ha hvh trunc
  set c₁ := min cstar 1 with hc₁
  have hc₁0 : 0 < c₁ := lt_min hcs one_pos
  set rate := min cstar (Real.sqrt (c₁ / (2 * (Cstar + 1)))) with hrate
  refine ⟨rate, 2 / c₁, lt_min hcs (Real.sqrt_pos.2 (div_pos hc₁0 (by linarith))),
    div_pos two_pos hc₁0, fun csp hcsp => ?_⟩
  obtain ⟨L₀, hL₀, H2⟩ := H1 csp hcsp
  refine ⟨L₀, hL₀, fun L hL h8 M M' p Cc ac hM hM' hp hCc hac => ?_⟩
  obtain ⟨τ₀, σ₀, hτ₀, hσ₀, hσ₀1, H3⟩ := H2 L hL h8 M M' p Cc ac hM hM' hp hCc hac
  refine ⟨min τ₀ 1, σ₀, lt_min hτ₀ one_pos, hσ₀, hσ₀1,
    fun tests ht hr j Ader Ch ch hCh hch => ?_⟩
  have hσ0 : 0 < tests.σ := hr.2.2.1
  have hσsmall : tests.σ < 1/100 := by
    refine lt_of_le_of_lt (hr.2.2.2.1.trans ?_) hσ₀1
    exact mul_le_of_le_one_right hσ₀.le (hr.2.1.trans (min_le_right _ _))
  obtain ⟨b₀, hb₀, H4⟩ := H3 tests ht ⟨hr.1, hr.2.1.trans (min_le_left _ _), hr.2.2⟩ j Ader Ch ch
    hCh hch
  refine ⟨b₀, hb₀, ?_⟩
  intro g g' D D' η s₀ same hb hpair A A' s m hA hLs hm P hP i i' hi fr hfr V V' hV u v hu0 hu1
    hv0 hv1 W μ
  obtain ⟨hgL, hg'L, _, _, _, htests, htests', htrunc, htrunc', hbb, hin, hin', hsame, hcross, _⟩ :=
    hpair
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (by omega : 1 ≤ 10) (hL₀.trans hL)
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1
  have hDb : 0 < D.b := one_pos.trans_le (hb₀.trans hb)
  -- The connected common graph and its metric.
  obtain ⟨_, _, hgraph⟩ := GluedGraphGrowth.proof
  obtain ⟨_, _, hconn, _⟩ := hgraph g g' hin.1 hin'.1 (hgL.trans hg'L.symm) A A' hA s
    (hgL ▸ hLs) m (fun h => hsame (hm ▸ h))
    (fun h => ⟨(hcross (hm ▸ h)).1, (hcross (hm ▸ h)).2.1⟩) P hP
  let _ : PseudoMetricSpace (Glued P) := graphMetric hconn
  have hframe : ∀ (g₁ : Grid) (D₁ : ConditionalData g₁ d) (V₁ : Config g₁.Y (d+1)),
      Stiff.IsFrame (fun x => (D₁.centres V₁ x : Amb (d+1)))
        (fun x => fr (D₁.centres V₁ x)) := by
    intro g₁ D₁ V₁ x
    have h1 : ‖(D₁.centres V₁ x : Amb (d+1))‖ = 1 := by simp
    exact ⟨h1, (hfr _ h1).1, (hfr _ h1).2⟩
  -- The four endpoint potentials on the common graph.
  have hend : ∀ t gr : Bool, ∃ (G : EuclidCoords (Glued P) d → ℝ) (K : Glued P → Glued P → ℝ),
      BlockPotential G (c₁ / (L : ℝ)^2) K ∧
      (∀ x, ∑ y, dist x y ^ 2 * Real.exp (cstar / L * dist x y) * K x y ≤ Cstar) ∧
      ∀ z ∈ diskDomain tests.σ, G z = gluedPotential P D D' V V' fr i i' t gr z := by
    intro t gr
    cases gr
    · obtain ⟨hpot, hrange, hagree⟩ := H4 g hgL D htests htrunc hb hin (V t) (hV t).1 _
        (hframe g D (V t))
      obtain ⟨G, K, h1, h2, h3⟩ := endpoint (S := Glued P) hcs hCs.le hL1 g (by rw [hgL]) D (V t)
        _ hpot hrange hagree i (fun x y => by
          change ((gluedGraph P).dist (i x) (i y) : ℝ) ≤ siteDist x y
          exact_mod_cast dist_left_le P i i' hi x y)
      exact ⟨G, K, h1, h2, h3⟩
    · obtain ⟨hpot, hrange, hagree⟩ := H4 g' hg'L D' htests' htrunc' (hbb ▸ hb) hin' (V' t)
        (hV t).2 _ (hframe g' D' (V' t))
      obtain ⟨G, K, h1, h2, h3⟩ := endpoint (S := Glued P) hcs hCs.le hL1 g' (by rw [hg'L]) D'
        (V' t) _ hpot hrange hagree i' (fun x y => by
          change ((gluedGraph P).dist (i' x) (i' y) : ℝ) ≤ siteDist x y
          exact_mod_cast dist_right_le P i i' hi x y)
      exact ⟨G, K, h1, h2, h3⟩
  choose G K hG hK hGa using hend
  have hγ : 0 < c₁ / (L : ℝ)^2 := div_pos hc₁0 (pow_pos hL0 2)
  have haL : 0 < cstar / (L : ℝ) := div_pos hcs hL0
  obtain ⟨hprob, hcov⟩ := mixture (ι := Glued P) ht (diskRadius_lt hσ0.le hσsmall) (by linarith)
    hDb hγ haL hCs.le D.radial (htests ▸ D.penCut) D.wallCut G K hG hK hu0 hu1 hv0 hv1
  set e : (univ : Finset (Glued P)) ≃ Glued P := Equiv.subtypeUnivEquiv mem_univ with he
  have hW : ∀ z ∈ diskDomain tests.σ, W z =
      (fun w => diskMix (fun t gr y => G t gr (reindexL e.symm y)) u v w +
        ∑ x, diskSite tests D.b (euclidSite w x)) (reindexL e z) := by
    intro z hz
    have h1 : reindexL e.symm (reindexL e z) = z := by
      funext q
      rw [reindexL_apply, reindexL_apply, e.apply_symm_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [diskMix, h1, hGa _ _ z hz]
    · exact (Fintype.sum_equiv e _ _ fun x => rfl).symm
  obtain ⟨h1, h2⟩ := transfer e W _ hW _ hprob hcov
  refine ⟨h1, fun f h hf hh hC => (h2 f h hf hh hC).trans_eq ?_⟩
  -- The kernel in the graph distance.
  have hrL : euclidRate (c₁ / (L : ℝ)^2) (cstar / L) Cstar = rate / L := by
    have h3 : c₁ / (L : ℝ)^2 / (2 * (Cstar + 1)) = c₁ / (2 * (Cstar + 1)) / (L : ℝ)^2 :=
      div_right_comm _ _ _
    rw [euclidRate, h3, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hL0.le,
      min_div_div_right hL0.le, hrate]
  have hker : ∀ x y : Glued P,
      euclidKernel (c₁ / (L : ℝ)^2) (cstar / L) Cstar (e.symm x) (e.symm y) =
        2 / c₁ * (L : ℝ)^2 * Real.exp (-rate * (gluedGraph P).dist x y / L) := by
    intro x y
    have h4 : dist (e.symm x) (e.symm y) = ((gluedGraph P).dist x y : ℝ) := rfl
    rw [euclidKernel, hrL, h4, div_div_eq_mul_div]
    congr 1
    · ring
    · congr 1
      ring
  simp only [hker, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

end SigmaModel
