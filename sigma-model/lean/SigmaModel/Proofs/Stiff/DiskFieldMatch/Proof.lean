module

public import SigmaModel.Statements.Stiff.MatchedParts
import SigmaModel.Proofs.Stiff.DiskFieldMatch.Restrict
import SigmaModel.Proofs.Stiff.RegularOutput.Proof
import SigmaModel.Proofs.Stiff.RegularSize.MovingFrame

/-!
# DiskFieldMatch
Target: `DiskFieldMatch.Stmt`, P2:L2785–2788, L2800–2817, L2829–2832. At a point of the disk the
spins of both grids and both endpoints exist, lie in the chart, agree at lifted sites and change
only near the changed blocks. The chart is from `RegularOutput`, the equality of the centres of
the two grids from `CentreAgreement`, applied to the restriction of the match to a ball about one
block. The identification of lifted sites is the gluing relation itself.
-/

public section

namespace SigmaModel.DiskFieldMatch

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

/-- At a point of the disk the graph spin is a unit vector within `2σ` of its centre. -/
private theorem spin_bounds {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1/100) {T : Amb (d+1)}
    (hT : ‖T‖ = 1) {E : Amb d → Amb (d+1)} (hE : ∃ e : Amb d →ₗᵢ[ℝ] Amb (d+1), E = e)
    (horth : ∀ a, inner ℝ T (E a) = 0) {z : Amb d} (hz : ‖z‖ < diskRadius σ) :
    ‖spinAt T E z‖ = 1 ∧ ‖spinAt T E z - T‖ ≤ 2 * σ := by
  obtain ⟨e, he⟩ := hE
  have hEz : ‖E z‖ = ‖z‖ := by rw [he]; exact e.norm_map z
  have h2 : 0 ≤ 1 - 2 * σ^2 := by nlinarith
  have h3 : 0 ≤ 1 - (1 - 2 * σ^2)^2 := by
    have h4 : 1 - 2 * σ^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr h4)]
  have hsq : ‖z‖^2 < 1 - (1 - 2 * σ^2)^2 := by
    have h := pow_lt_pow_left₀ hz (norm_nonneg z) two_ne_zero
    rwa [diskRadius, Real.sq_sqrt h3] at h
  have hz1 : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z, sq_nonneg (1 - 2 * σ^2)]
  refine ⟨RegularSizeEstimate.norm_spinAt_eq_one hT hEz (horth z) hz1, ?_⟩
  have h1 : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  have ha : 1 - 2 * σ^2 ≤ Real.sqrt (1 - ‖z‖^2) := by
    rw [← Real.sqrt_sq h2]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsplit : spinAt T E z - T = (Real.sqrt (1 - ‖z‖^2) - 1) • T + E z := by
    simp only [spinAt, sub_smul, one_smul]
    abel
  have hn : ‖spinAt T E z - T‖^2 = 2 - 2 * Real.sqrt (1 - ‖z‖^2) := by
    rw [hsplit, norm_add_sq_real, real_inner_smul_left, horth z, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hT, hEz]
    linear_combination Real.sq_sqrt h1
  exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (by rw [hn]; nlinarith)

/-- The spins of one grid at a point of the disk exist and lie in the chart. -/
private theorem exists_diskField {g : Grid} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ConditionalData g d) (V : Config g.Y (d+1)) {fr : Amb (d+1) → Amb d → Amb (d+1)}
    (hfr : IsSpinFrame fr) (emb : g.X ↪ ι) {z : EuclidCoords ι d} (hσ : 0 < D.tests.σ)
    (hσ' : D.tests.σ < 1/100) (hz : z ∈ diskDomain D.tests.σ)
    (hsupp : ∀ q : Config g.X (d+1), (∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ) →
      q ∈ chart (D.tests.τ/2)) :
    ∃ q : Config g.X (d+1), IsDiskField D V fr emb z q ∧ q ∈ chart (D.tests.τ/2) := by
  have h : ∀ x : g.X,
      ‖spinAt (D.centres V x : Amb (d+1)) (fr (D.centres V x)) (euclidSite z (emb x))‖ = 1 ∧
      ‖spinAt (D.centres V x : Amb (d+1)) (fr (D.centres V x)) (euclidSite z (emb x))
        - (D.centres V x : Amb (d+1))‖ ≤ 2 * D.tests.σ := by
    intro x
    have hT : ‖(D.centres V x : Amb (d+1))‖ = 1 := by simp
    exact spin_bounds hσ hσ' hT (hfr _ hT).1 (hfr _ hT).2 (hz (emb x))
  let q : Config g.X (d+1) := fun x =>
    ⟨spinAt (D.centres V x : Amb (d+1)) (fr (D.centres V x)) (euclidSite z (emb x)),
      mem_sphere_zero_iff_norm.mpr (h x).1⟩
  exact ⟨q, fun _ => rfl, hsupp q fun x => (h x).2⟩

/-- A centre field of range `j` does not change farther than `2j+1` from the changed set. -/
private theorem centres_unchanged {g : Grid} {n j : ℕ} {τ : ℝ}
    {S : Config g.Y n → Config g.X n} (hS : g.LocalCentres τ j S) {A : Finset g.Y}
    {V : Bool → Config g.Y n} (hV : ∀ Y ∉ A, V false Y = V true Y) (x : g.X)
    (hx : g.index x ∉ neighbourhood A (2*j+1)) : S (V true) x = S (V false) x := by
  refine hS.2.1 _ _ _ fun Y hY => (hV Y fun hYA => hx ?_).symm
  obtain ⟨v, h1, h2, he⟩ := (FineMatch.mem_ball_iff_offs _ _ _).mp hY
  refine mem_nbhd.mpr ⟨Y, hYA, ?_⟩
  rw [Bg.PathGeometry.dist_comm, he]
  exact (FineMatch.siteDist_add_offs_le _ _).trans (by omega)

/-- The centres of the two grids agree at lifted sites deep inside the match. -/
private theorem centres_match {g g' : Grid} {d : ℕ} {A : Finset g.Y} {A' : Finset g'.Y}
    {s s₀ : ℕ} {m : Match A A' s} {P : RulePatchMap g.index id g'.index id m}
    {D : ConditionalData g d} {D' : ConditionalData g' d} {same : Bool}
    (hg : g.Legal) (hg' : g'.Legal) (hL : g.L = g'.L) (hP : P.GridOffsets)
    (hsame : m.sameGrid = same)
    (hcross : same = false → g'.remainder = 0)
    (hc : CentreAgreement D D' same (s₀/100)) (hs₀ : s₀ ≤ 2*s+1) (hs : 8 * (g.L+1) ≤ s)
    (V : Config g.Y (d+1)) (V' : Config g'.Y (d+1)) (hV : V ∈ chart (4 * D.tests.τ))
    (hV' : V' ∈ chart (4 * D'.tests.τ)) (hm : m.agree V V')
    (x : {x : g.X // g.index x ∈ neighbourhood A s})
    (hx : g.index x.val ∈ neighbourhood A (3*s/4)) :
    D.centres V x.val = D'.centres V' (P.fine x).val := by
  obtain ⟨m₁, hgrid, hsign, hshift, hin⟩ := exists_singleton_match m (s := s/8)
    ⟨g.index x.val, x.property⟩ hx (by omega) _ (P.fine_block x).symm
  refine hc V hV V' hV' x.val (P.fine x).val (s/8) (by omega) m₁ (hgrid.trans hsame) ?_ ?_
  swap
  · intro Z
    obtain ⟨hZ, he⟩ := hin Z
    rw [he]
    exact hm ⟨Z.val, hZ⟩
  refine ⟨hL, fun i => ?_⟩
  have hi := hP x i
  dsimp only at hi ⊢
  rw [hsign]
  refine ⟨hi.1, hi.2, fun h => ?_⟩
  have h' : m₁.sameGrid = false ∨ m₁.sign i ≠ 1 ∨ m₁.shift i ≠ 0 := by
    rw [hsign]
    exact h.imp_right Or.symm
  have hrem : g.remainder < g.L := hg.2.2.2.1
  have hmar := (m₁.margin _ (Finset.mem_singleton_self _) i h').1
  have htar : g'.remainder ≤ (![(g'.index (P.fine x).val).1.val,
      (g'.index (P.fine x).val).2.val] : Fin 2 → ℕ) i := by
    cases hb : m.sameGrid with
    | false =>
      rw [hcross (hsame.symm.trans hb)]
      exact Nat.zero_le _
    | true =>
      have hrem' : g'.remainder < g'.L := hg'.2.2.2.1
      have h₁ : m₁.sameGrid = true := hgrid.trans hb
      have hmar' := (m₁.target_margin _ (Finset.mem_singleton_self _) i h₁
        (h'.resolve_left (by rw [h₁]; simp))).1
      omega
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, ite_true] at hmar htar ⊢
    exact ⟨by omega, htar⟩
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
      ite_false] at hmar htar ⊢
    exact ⟨by omega, htar⟩

end SigmaModel.DiskFieldMatch

namespace SigmaModel

open DiskFieldMatch SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

/-- **p.grad.grids, the spins at a point of the disk** (P2:L2785–2788, L2800–2817,
L2829–2832). -/
theorem DiskFieldMatch.proof : DiskFieldMatch.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh _ η csp _ hcsp
  obtain ⟨L₀, _, hout⟩ := RegularOutput.proof d hd φ hφ c B a vh hc hB ha hvh csp hcsp
  refine ⟨max L₀ 1000001, by omega, fun L hL h8 M M' p Cc ac hM hM' hp hCc hac => ?_⟩
  have h8' : 8 ≤ (L : ℝ) * csp :=
    h8.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
  obtain ⟨τ₀, σ₀, hτ₀, hτ₁, hσ₀, hσ₁, hout⟩ := hout L (le_trans (le_max_left _ _) hL) h8'
    (fun _ => M) (fun _ => hM) M' p Cc ac hM' hp hCc hac
  refine ⟨τ₀, σ₀, hτ₀, hσ₀, hσ₁, ?_⟩
  intro tests htests hrad j Ader Ch ch hCh hch g g' D D' s₀ same hs₀ hpair A A' s m _ hs hsame
    P hP i i' hglue fr hfr V V' hV z hz
  obtain ⟨hgL, hg'L, _, hφ₁, hφ₂, ht, ht', _, _, _, hin, hin', _, hcross, _, hcentre, _⟩ :=
    hpair
  have hτ : 0 < tests.τ := hrad.1
  have hσ : 0 < tests.σ := hrad.2.2.1
  have hσ' : tests.σ < 1/100 := by
    have h1 : tests.τ < 1 := lt_of_le_of_lt hrad.2.1 hτ₁
    have h2 := mul_le_mul_of_nonneg_left h1.le hσ₀.le
    linarith [hrad.2.2.2.1]
  have hsupp := (hout tests htests hrad j Ader Ch ch hCh hch g hgL D hφ₁ ht hin).1
  have hsupp' := (hout tests htests hrad j Ader Ch ch hCh hch g' hg'L D' hφ₂ ht' hin').1
  have h2 : ∀ t, V t ∈ chart (2 * tests.τ) ∧ V' t ∈ chart (2 * tests.τ) := fun t =>
    ⟨fun e => ((hV.1 t).1 e).trans_le (by linarith),
      fun e => ((hV.1 t).2.1 e).trans_le (by linarith)⟩
  have hq : ∀ t, ∃ q, IsDiskField D (V t) fr i z q ∧ q ∈ chart (tests.τ/2) := by
    intro t
    have h := exists_diskField D (V t) hfr i (z := z) (by rw [ht]; exact hσ)
      (by rw [ht]; exact hσ') (by rw [ht]; exact hz)
      (fun q hq => by rw [ht] at hq ⊢; exact ((hsupp _ (h2 t).1).2 q hq).1)
    rwa [ht] at h
  have hq' : ∀ t, ∃ q, IsDiskField D' (V' t) fr i' z q ∧ q ∈ chart (tests.τ/2) := by
    intro t
    have h := exists_diskField D' (V' t) hfr i' (z := z) (by rw [ht']; exact hσ)
      (by rw [ht']; exact hσ') (by rw [ht']; exact hz)
      (fun q hq => by rw [ht'] at hq ⊢; exact ((hsupp' _ (h2 t).2).2 q hq).1)
    rwa [ht'] at h
  choose q hq hqc using hq
  choose q' hq' hqc' using hq'
  refine ⟨q, q', fun t => ⟨hq t, hqc t, hq' t, hqc' t⟩, fun t x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have hsize : 8 * (g.L+1) ≤ s := by omega
    have hc : D.centres (V t) x.val = D'.centres (V' t) (P.fine x).val :=
      centres_match hin.1 hin'.1 (hgL.trans hg'L.symm) hP hsame
        (fun h => (hcross h).2.2) hcentre hs hsize (V t) (V' t)
        (fun e => ((h2 t).1 e).trans_le (by rw [ht]; linarith))
        (fun e => ((h2 t).2 e).trans_le (by rw [ht']; linarith)) (hV.1 t).2.2 x hx
    have hi : i x.val = i' (P.fine x).val := by
      rw [hglue.1 t x.val, hglue.2 t (P.fine x).val]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨t, x, hx, rfl, rfl⟩)))
    exact ⟨hc, Subtype.ext (by rw [hq t x.val, hq' t (P.fine x).val, hc, hi])⟩
  · obtain ⟨_, _, _, _, _, _, _, ⟨_, hC⟩, _⟩ := hin
    have hc := centres_unchanged hC.2.1 hV.2.1 x hx
    exact ⟨hc, Subtype.ext (by rw [hq true x, hq false x, hc])⟩
  · obtain ⟨_, _, _, _, _, _, _, ⟨_, hC⟩, _⟩ := hin'
    have hc := centres_unchanged hC.2.1 hV.2.2 x hx
    exact ⟨hc, Subtype.ext (by rw [hq' true x, hq' false x, hc])⟩

end SigmaModel
