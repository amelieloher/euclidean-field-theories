module

public import SigmaModel.Proofs.Stiff.GluedIncrement.Mixed
public import SigmaModel.Proofs.Stiff.GraphGrowth.Proof

/-!
# `GluedIncrement` (p.grad.grids, e.clk.outinc, Paper 2, P2:L2859–2873)

The increment estimate before the prefactor is absorbed in the threshold, from the other statements
of the division of p.grad.grids. The match is restricted to half its margin (`MatchedPatch`), the
two grids are put on one graph (`GluedGraphGrowth`, proved), the logarithms of the regular factors
are the disk integrals (`DiskRepresentation`), and the mixed difference of the four integrals is
bounded with `MatchedChangeField`, `MatchedChangeGrid`, `GluedCovariance` and `DiskIncrement`.
An empty change is trivial. `Final.lean` supplies the inputs which have proofs.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped NNReal ENNReal

namespace SigmaModel

namespace GluedIncrement

/-- An empty changed set is matched with an empty one. -/
private theorem match_empty {R R' : ℕ} [NeZero R] [NeZero R'] {A' : Finset (Site R' R')} {s : ℕ}
    (m : Match (∅ : Finset (Site R R)) A' s) : A' = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
  have hmem : y ∈ neighbourhood A' s :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, by simp [siteDist]⟩
  have h := (m.equiv.symm ⟨y, hmem⟩).property
  obtain ⟨-, z, hz, -⟩ := Finset.mem_filter.1 h
  exact absurd hz (Finset.notMem_empty _)

private theorem chart_two {n R : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {q : Config (Site R R) n}
    (hq : q ∈ chart τ) : q ∈ chart (2 * τ) := fun e =>
  lt_of_lt_of_le (hq e) (by linarith)

/-- The last comparison: the increments of the outgoing energies from the mixed difference of the
logarithms, and the half margin in the exponent. -/
private theorem close_bound {l₀ l₁ l₀' l₁' b θ γ Q P : ℝ} {s : ℕ} (hb : 0 < b) (hθ : 1/2 ≤ θ)
    (hγ : 0 ≤ γ) (hQ : 0 ≤ Q) (hP : Q ≤ P)
    (h : |(l₁' / b - l₀' / b) - (l₁ / b - l₀ / b)| ≤
      Q * Real.exp (-(γ * (s/2 : ℕ)) / 10)) :
    |(-l₁ / (θ * b) - -l₀ / (θ * b)) - (-l₁' / (θ * b) - -l₀' / (θ * b))| ≤
      2 * P * Real.exp (γ / 20) * Real.exp (-(2 * (γ / 40)) * s) := by
  have hθ0 : 0 < θ := by linarith
  have e : (-l₁ / (θ * b) - -l₀ / (θ * b)) - (-l₁' / (θ * b) - -l₀' / (θ * b)) =
      ((l₁' / b - l₀' / b) - (l₁ / b - l₀ / b)) / θ := by
    field_simp
    ring
  have hexp : Real.exp (-(γ * (s/2 : ℕ)) / 10) ≤
      Real.exp (γ / 20) * Real.exp (-(2 * (γ / 40)) * s) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : (s : ℝ) ≤ 2 * ((s/2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show s ≤ 2 * (s/2) + 1 by omega)
    have := mul_le_mul_of_nonneg_left h2 hγ
    linarith
  have hP0 : 0 ≤ P := hQ.trans hP
  have hB := h.trans (mul_le_mul hP hexp (Real.exp_pos _).le hP0)
  rw [e, abs_div, abs_of_pos hθ0, div_le_iff₀ hθ0]
  refine hB.trans ?_
  have h0 : 0 ≤ P * Real.exp (γ / 20) * Real.exp (-(2 * (γ / 40)) * s) := by positivity
  have := mul_le_mul_of_nonneg_left hθ h0
  linarith

/-- `GluedIncrement` from all the other statements of its part. -/
theorem proof_of_inputs (hmatch : MatchedPatch.Stmt) (hrep : DiskRepresentation.Stmt)
    (hcov : GluedCovariance.Stmt) (hinc : DiskIncrement.Stmt) (hfield : MatchedChangeField.Stmt)
    (hgrid : MatchedChangeGrid.Stmt) : GluedIncrement.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc
  obtain ⟨κ, C₀, hκ, hC₀, hcov⟩ := hcov d hd φ hφ c B a vh hc hB ha hvh trunc
  obtain ⟨rF, hrF, hfield⟩ := hfield d hd φ hφ c B a vh hc hB ha hvh trunc
  obtain ⟨rG, hrG, hgrid⟩ := hgrid d hd φ hφ c B a vh hc hB ha hvh trunc
  obtain ⟨Cgr, -, hgrowth⟩ := GluedGraphGrowth.proof
  obtain ⟨γ, hγ, hγF, hγG, hγκ⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ rF ∧ γ ≤ rG ∧ 4 * γ ≤ κ := by
    refine ⟨min (min rF rG) (κ / 4), lt_min (lt_min hrF hrG) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    linarith [min_le_right (min rF rG) (κ / 4)]
  refine ⟨γ / 40, by positivity, fun η csp hη hηr hcsp => ?_⟩
  obtain ⟨L₁, hL₁, hfield⟩ := hfield η csp hη (by linarith) hcsp
  obtain ⟨L₂, -, hgrid⟩ := hgrid η csp hη (by linarith) hcsp
  obtain ⟨L₃, -, hcov⟩ := hcov csp hcsp
  obtain ⟨L₄, -, hrep⟩ := hrep d hd φ hφ c B a vh hc hB ha hvh csp hcsp
  refine ⟨max (max L₁ L₂) (max L₃ L₄), by omega,
    fun L hL hLc M M' p Cc ac hM hM' hp hCc hac => ?_⟩
  have hLcsp : 8 ≤ (L : ℝ) * csp :=
    hLc.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
  have hL0 : 0 < L := by omega
  obtain ⟨τ₁, σ₁, CF, hτ₁, hσ₁, hσ₁', hCF, hfield⟩ :=
    hfield L (by omega) hLc M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨τ₂, σ₂, CN, hτ₂, hσ₂, -, hCN, hgrid⟩ :=
    hgrid L (by omega) hLc M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨τ₃, σ₃, hτ₃, hσ₃, -, hcov⟩ := hcov L (by omega) hLcsp M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨τ₄, σ₄, hτ₄, hσ₄, -, hrep⟩ := hrep L (by omega) hLcsp M M' p Cc ac hM hM' hp hCc hac
  set S : ℝ := Cgr * growthSum (2 * γ / L) with hS
  set K : ℝ := CF * (1 + C₀ * (L : ℝ) ^ 2 * CN * S ^ 2) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min (min τ₁ τ₂) (min τ₃ τ₄), min (min σ₁ σ₂) (min σ₃ σ₄),
    2 * (K * CF) * Real.exp (γ / 20), lt_min (lt_min hτ₁ hτ₂) (lt_min hτ₃ hτ₄),
    lt_min (lt_min hσ₁ hσ₂) (lt_min hσ₃ hσ₄),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hσ₁', by positivity,
    fun tests hv hrad j Ader Ch ch hCh hch => ?_⟩
  have hrad₁ : ConditionalRadii tests τ₁ σ₁ := radii_mono hrad
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _))
  have hrad₂ : ConditionalRadii tests τ₂ σ₂ := radii_mono hrad
    ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_right _ _))
  have hrad₃ : ConditionalRadii tests τ₃ σ₃ := radii_mono hrad
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _))
  have hrad₄ : ConditionalRadii tests τ₄ σ₄ := radii_mono hrad
    ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  have hτ : 0 < tests.τ := hrad.1
  have hσ : 0 < tests.σ := hrad.2.2.1
  have hσsmall : tests.σ < 1/100 := by
    have h1 := hrad₁.2.2.2.1
    have h2 : tests.τ < 1 := hv.2.2.2.2.2.1
    have h3 : σ₁ * tests.τ ≤ σ₁ * 1 := mul_le_mul_of_nonneg_left h2.le hσ₁.le
    linarith
  obtain ⟨b₁, hb₁, hfield⟩ := hfield tests hv hrad₁ j Ader Ch ch hCh hch
  obtain ⟨b₂, -, hgrid⟩ := hgrid tests hv hrad₂ j Ader Ch ch hCh hch
  obtain ⟨b₃, -, hcov⟩ := hcov tests hv hrad₃ j Ader Ch ch hCh hch
  have hrep := hrep tests hv hrad₄ j Ader Ch ch hCh hch
  refine ⟨max (max b₁ b₂) b₃, hb₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun g g' D D' s₀ same hb hs₀ hpair θ hθ _ => ?_⟩
  intro A A' s hs m hm q₀ q₁ v₀ v₁ hq₀ hq₁ hv₀ hv₁ hqo hvo hag₀ hag₁
  rcases A.eq_empty_or_nonempty with hA | hA
  · subst hA
    have hA' := match_empty m
    have e1 : q₀ = q₁ := funext fun x => hqo x (Finset.notMem_empty _)
    have e2 : v₀ = v₁ := funext fun x => hvo x (by rw [hA']; exact Finset.notMem_empty _)
    subst e1 e2
    simp
  have hpair' := hpair
  obtain ⟨hgL, hg'L, -, hφ1, hφ2, ht1, ht2, -, -, hbb, hin, hin', hsame, hcross, -⟩ := hpair'
  have hg : g.Legal := hin.1
  have hg' : g'.Legal := hin'.1
  have hgg : g.L = g'.L := hgL.trans hg'L.symm
  have hb0 : 0 < D.b := lt_of_lt_of_le one_pos <|
    hb₁.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hb)
  -- the match of half the margin and the common graph
  obtain ⟨m', hm', hag, P, hP⟩ := hmatch g g' hg hg' hgg A A' s m hA (by omega)
    (fun h => hsame (hm.symm.trans h)) (fun h => (hcross (hm.symm.trans h)).2.2)
  have hm'' : m'.sameGrid = same := hm'.trans hm
  obtain ⟨hinj, hinj', hconn, hball⟩ := hgrowth g g' hg hg' hgg A A' hA (s/2) (by omega) m'
    (fun h => hsame (hm''.symm.trans h))
    (fun h => ⟨(hcross (hm''.symm.trans h)).1, (hcross (hm''.symm.trans h)).2.1⟩) P hP
  let i : g.X ↪ Glued P := ⟨fun x => Stiff.glue P (.inl (false, x)), hinj false⟩
  let i' : g'.X ↪ Glued P := ⟨fun x => Stiff.glue P (.inr (false, x)), hinj' false⟩
  have hig : IsGluing P i i' := by
    refine ⟨fun t x => ?_, fun t x => ?_⟩
    · cases t
      · rfl
      · exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨x, rfl, rfl⟩))
    · cases t
      · rfl
      · exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨x, rfl, rfl⟩)))
  obtain ⟨fr, hfr⟩ := exists_spinFrame d
  let V : Bool → Config g.Y (d+1) := fun t => bif t then q₁ else q₀
  let V' : Bool → Config g'.Y (d+1) := fun t => bif t then v₁ else v₀
  have hVc : ∀ t, V t ∈ chart tests.τ := fun t => by cases t <;> assumption
  have hVc' : ∀ t, V' t ∈ chart tests.τ := fun t => by cases t <;> assumption
  have hmf : MatchedFields tests.τ m' V V' := by
    refine ⟨fun t => ⟨hVc t, hVc' t, ?_⟩, hqo, hvo⟩
    cases t
    · exact hag _ _ _ hag₀
    · exact hag _ _ _ hag₁
  have hs2 : s₀ ≤ 2 * (s/2) + 1 := by omega
  obtain ⟨hXne, hXcard, hF⟩ := hfield g g' D D' s₀ same
    (((le_max_left _ _).trans (le_max_left _ _)).trans hb) hs₀ hpair A A' (s/2) m' hA hs2 hm''
    P hP i i' hig fr hfr V V' hmf
  have hN := hgrid g g' D D' s₀ same
    (((le_max_right _ _).trans (le_max_left _ _)).trans hb) hs₀ hpair A A' (s/2) m' hA hs2 hm''
    P hP i i' hig fr hfr V V' hmf
  have hC := hcov g g' D D' η s₀ same ((le_max_right _ _).trans hb) hpair A A' (s/2) m' hA
    (by omega) hm'' P hP i i' hig fr hfr V V'
    (fun t => ⟨chart_two hτ.le (hVc t), chart_two hτ.le (hVc' t)⟩)
  have hR := hrep g hgL D hφ1 ht1 hin (Glued P) i
  have hR' := hrep g' hg'L D' hφ2 ht2 hin' (Glued P) i'
  simp only [← hbb] at hR'
  -- the frames at the centres
  have hE : ∀ W : Config g.Y (d+1),
      Stiff.IsFrame (fun x => (D.centres W x : Amb (d+1))) (fun x => fr (D.centres W x)) :=
    fun W x => by
      have h1 : ‖(D.centres W x : Amb (d+1))‖ = 1 := by simp
      exact ⟨h1, (hfr _ h1).1, (hfr _ h1).2⟩
  have hE' : ∀ W : Config g'.Y (d+1),
      Stiff.IsFrame (fun x => (D'.centres W x : Amb (d+1))) (fun x => fr (D'.centres W x)) :=
    fun W x => by
      have h1 : ‖(D'.centres W x : Amb (d+1))‖ = 1 := by simp
      exact ⟨h1, (hfr _ h1).1, (hfr _ h1).2⟩
  have hrepr := hR.2 q₀ (chart_two hτ.le hq₀) q₁ (chart_two hτ.le hq₁) _ _ (hE q₀) (hE q₁)
  have hrepr' := hR'.2 v₀ (chart_two hτ.le hv₀) v₁ (chart_two hτ.le hv₁) _ _ (hE' v₀) (hE' v₁)
  -- the four potentials
  set G : Bool → Bool → EuclidCoords (Glued P) d → ℝ :=
    fun t a => gluedPotential P D D' V V' fr i i' t a with hGdef
  set J : EuclidCoords (Glued P) d → ℝ :=
    fun z => ∑ x, diskSite tests D.b (euclidSite z x) with hJdef
  have hsite := diskSite_regular (d := d) hv hσsmall hb0
  have hJc : ContinuousOn J (diskDomain tests.σ) := by
    refine continuousOn_finsetSum _ fun x _ => ?_
    exact hsite.1.comp (continuous_euclidSite x).continuousOn fun z hz => hz x
  have hJ0 : ∀ z ∈ diskDomain tests.σ, 0 ≤ J z := fun z hz =>
    Finset.sum_nonneg fun x _ => hsite.2 _ (hz x)
  have hGs : ∀ t a, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (G t a) (diskDomain tests.σ) ∧
      ∃ C : ℝ, ∀ z ∈ diskDomain tests.σ, |G t a z| ≤ C ∧
        ∀ x, ‖euclidSite (euclidGrad (G t a) z) x‖ ≤ C := by
    intro t a
    cases a
    · exact (hR.1 (V t) (chart_two hτ.le (hVc t)) _ (hE _)).2
    · exact (hR'.1 (V' t) (chart_two hτ.le (hVc' t)) _ (hE' _)).2
  have hpos : ∀ t a, 0 < diskPartition tests.σ D.b (fun z => G t a z + J z) := by
    intro t a
    cases a
    · exact (hR.1 (V t) (chart_two hτ.le (hVc t)) _ (hE _)).1
    · exact (hR'.1 (V' t) (chart_two hτ.le (hVc' t)) _ (hE' _)).1
  have hR1 : 1 ≤ 1 + tests.σ⁻¹ := le_add_of_nonneg_right (inv_nonneg.2 hσ.le)
  have hsR : (0 : ℝ) ≤ ((s/2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmixed := mixed_le hinc hb0 G J hJc hJ0 hGs hpos (gluedGraph P) hconn hball
    (X := gluedChange P j) hXne (L := L) (s := s/2) hL0 (γ := γ) (κ := κ) (C₀ := C₀) (CF := CF)
    (CN := CN) (R := 1 + tests.σ⁻¹) hγ hγκ hC₀.le hCF.le hCN.le hR1
    (fun z hz => by
      refine (hF z hz).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (mul_nonneg hCF.le (Nat.cast_nonneg _)))
      have h1 := mul_le_mul_of_nonneg_right hγF hsR
      have h2 := mul_nonneg hγ.le hsR
      linarith)
    (fun z hz t x l hl => by
      refine ((hF z hz).2 t x l hl).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCF.le)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right hγF (Nat.cast_nonneg (α := ℝ) l)
      linarith)
    (fun z hz t x => by
      have h := hN z hz t x
      have hCNR : CN ≤ CN * (1 + tests.σ⁻¹) := le_mul_of_one_le_right hCN.le hR1
      refine ⟨h.1.trans hCNR, fun hy => (h.2 hy).trans ?_⟩
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hCN.le.trans hCNR)
      have h1 := mul_le_mul_of_nonneg_right hγG hsR
      linarith)
    hC
  -- the energies of the two grids
  have eU : ∀ W : Config g.Y (d+1), D.output θ W =
      -Real.log (g.regularFactor φ tests D.b D.incoming.U D.centres D.Z W) / (θ * D.b) := by
    intro W
    rw [← hφ1, ← ht1]
    rfl
  have eU' : ∀ W : Config g'.Y (d+1), D'.output θ W =
      -Real.log (g'.regularFactor φ tests D.b D'.incoming.U D'.centres D'.Z W) / (θ * D.b) := by
    intro W
    rw [← hφ2, ← ht2, hbb]
    rfl
  rw [eU, eU, eU', eU']
  have hcount : K * (1 + tests.σ⁻¹) * (gluedChange P j).card ≤
      K * CF * (1 + j) ^ 2 * (1 + tests.σ⁻¹) * A.card := by
    have h := mul_le_mul_of_nonneg_left hXcard
      (mul_nonneg hK0.le (zero_le_one.trans hR1))
    linear_combination h
  have hQ : 0 ≤ K * (1 + tests.σ⁻¹) * (gluedChange P j).card :=
    mul_nonneg (mul_nonneg hK0.le (zero_le_one.trans hR1)) (Nat.cast_nonneg _)
  refine (close_bound (γ := γ) (s := s) (Q := K * (1 + tests.σ⁻¹) * (gluedChange P j).card)
    (P := K * CF * (1 + j) ^ 2 * (1 + tests.σ⁻¹) * A.card) hb0 hθ hγ.le hQ hcount ?_).trans_eq
    (by ring)
  rw [← sub_div, ← sub_div (Real.log _), hrepr, hrepr', sub_div, sub_div]
  exact hmixed

end GluedIncrement

end SigmaModel
