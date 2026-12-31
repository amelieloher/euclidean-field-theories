module

public import SigmaModel.Proofs.Stiff.RegularPotentialJets.Jets

/-!
# Jets of the quadratic term and of the area term (RegularPotentialJets, P2:L2643–2646)

The potential minus the composition of the incoming energy with the folded spins consists of the
difference of two quadratic forms in the moving frames and of the logarithms of the area.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.RegularPotentialJets

open SigmaModel.Compact SigmaModel.Stiff ConditionalTaylor

variable {K : Consts} {d : ℕ}

section General

variable {E α V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scalar product of two fields with different anchors. -/
theorem inner_anchor {Q : JetData E α} {z w : α} {N : ℕ} {f g : E → V} {C C' : ℝ}
    (hf : Q.Bd z N f 0 C 0) (hg : Q.Bd w N g 0 C' 0) :
    Q.Bd z N (fun p => inner ℝ (f p) (g p)) 0
      (2 ^ N * C * (C' * Real.exp (Q.r * Q.δ z w))) 0 :=
  (hf.inner (hg.anchor z)).mono le_rfl (add_zero (0 : ℤ)).ge le_rfl

/-- A double sum of pair terms with their own anchors. -/
theorem jet_double_sum {ι : Type*} [Fintype ι] {Q : JetData E α} {N : ℕ}
    {f : ι → ι → E → ℝ} (M : ι → ι → ℝ) {z : ι → α} {c : ι → ι → ℝ}
    (h : ∀ x y, Q.Bd (z x) N (f x y) 0 (c x y) 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ∑ x, ∑ y, M x y * f x y p) Q.U ∧
    ∀ a ≤ N, ∀ J : Fin a → Fin Q.m,
      ‖Q.jet (fun p => ∑ x, ∑ y, M x y * f x y p) J‖ ≤
        Q.τ ^ ((0 : ℤ) - a) * ∑ x, ∑ y, |M x y| * c x y * Q.wt (z x) 0 J := by
  have hA (x y : ι) : Q.Bd (z x) N (fun p => M x y * f x y p) 0 (|M x y| * c x y) 0 :=
    (h x y).const_smul (M x y)
  have hs (x : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => ∑ y, M x y * f x y p) Q.U :=
    ContDiffOn.sum fun y _ => (hA x y).smooth
  refine ⟨ContDiffOn.sum fun x _ => hs x, fun a ha J => ?_⟩
  have he : Q.jet (fun p => ∑ x, ∑ y, M x y * f x y p) J =
      ∑ x, ∑ y, Q.jet (fun p => M x y * f x y p) J := by
    rw [JetData.jet_sum (Q := Q) Finset.univ
      (f := fun x p => ∑ y, M x y * f x y p) (fun x _ => hs x) J]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact JetData.jet_sum (Q := Q) Finset.univ (f := fun y p => M x y * f x y p)
      (fun y _ => (hA x y).smooth) J
  rw [he, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  refine ((hA x y).bound a ha J).trans_eq ?_
  unfold JetData.env
  ring

end General

/-- The tangential part with the untruncated fine coordinate. -/
@[expose] noncomputable def zf (P : Pt K d) (x : P.g.X) (p : P.Par) : Amb (d+1) :=
  transport (P.T0 x) (P.Th x p) (P.frameMap x (P.read x p))

/-- The difference of the two quadratic terms at one pair of fine sites. -/
@[expose] noncomputable def pairTerm (P : Pt K d) (x y : P.g.X) (p : P.Par) : ℝ :=
  inner ℝ (zf P x p) (zf P y p) - inner ℝ (P.ex x p) (P.ex y p)

/-- The quadratic terms of the potential. -/
@[expose] noncomputable def quadTerm (P : Pt K d) (p : P.Par) : ℝ :=
  ∑ x, ∑ y, (P.g.A P.D.φ P.D.incoming.K x y / 2) * pairTerm P x y p

/-- The logarithms of the area. -/
@[expose] noncomputable def areaTerm (P : Pt K d) (p : P.Par) : ℝ :=
  (∑ x, Real.log (1 - ‖P.uu x p‖ ^ 2)) / (2 * P.D.b)

theorem pairTerm_bd (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1),
    (t = P.τ ∨ (t = 1 ∧ ∀ i y, P.I i = .inl y → ‖euclidSite P.z y‖ < P.τ / 32)) →
    ∀ x y, (scaled P t ht ht1).Bd (P.g.index x) 8 (pairTerm P x y) 0
      (C * (1 + ‖euclidSite P.z x‖) * (1 + ‖euclidSite P.z y‖) *
        Real.exp (K.r * P.dist (P.g.index x) (P.g.index y))) 0 := by
  obtain ⟨CF, hCF, hF⟩ := field_bd K d
  obtain ⟨Cu, hCu, hu⟩ := uu_bd8 K d
  refine ⟨2 ^ 8 * CF ^ 2 * (1 + Cu ^ 2), by positivity, fun P t ht ht1 hcase x y => ?_⟩
  have hz (w : P.g.X) : (scaled P t ht ht1).Bd (P.g.index w) 8 (zf P w) 0
      (CF * (1 + ‖euclidSite P.z w‖)) 0 :=
    hF P t ht ht1 w (P.read w) _ (read_bd P ht ht1 w)
  have hex (w : P.g.X) : (scaled P t ht ht1).Bd (P.g.index w) 8 (P.ex w) 0 (CF * Cu) 0 :=
    hF P t ht ht1 w (P.uu w) _ (hu P t ht ht1 hcase w)
  refine ((inner_anchor (hz x) (hz y)).sub (inner_anchor (hex x) (hex y))).mono
    le_rfl le_rfl ?_
  change 2 ^ 8 * (CF * (1 + ‖euclidSite P.z x‖)) * (CF * (1 + ‖euclidSite P.z y‖) *
        Real.exp (K.r * P.dist (P.g.index x) (P.g.index y))) +
      2 ^ 8 * (CF * Cu) * (CF * Cu * Real.exp (K.r * P.dist (P.g.index x) (P.g.index y))) ≤
    2 ^ 8 * CF ^ 2 * (1 + Cu ^ 2) * (1 + ‖euclidSite P.z x‖) * (1 + ‖euclidSite P.z y‖) *
      Real.exp (K.r * P.dist (P.g.index x) (P.g.index y))
  have hxy : (1 : ℝ) ≤ (1 + ‖euclidSite P.z x‖) * (1 + ‖euclidSite P.z y‖) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))
  have hc : 0 ≤ 2 ^ 8 * CF ^ 2 * Cu ^ 2 *
      Real.exp (K.r * P.dist (P.g.index x) (P.g.index y)) := by positivity
  have h := mul_le_mul_of_nonneg_left hxy hc
  linear_combination h

theorem quadTerm_jet (K : Consts) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Pt K d) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1),
    (t = P.τ ∨ (t = 1 ∧ ∀ i y, P.I i = .inl y → ‖euclidSite P.z y‖ < P.τ / 32)) →
    ContDiffOn ℝ (⊤ : ℕ∞) (quadTerm P) (scaled P t ht ht1).U ∧
    ∀ a ≤ 8, ∀ J : Fin a → Fin P.m,
      ‖(scaled P t ht ht1).jet (quadTerm P) J‖ ≤ t ^ ((0 : ℤ) - a) *
        ∑ x, ∑ y, |P.g.A P.D.φ P.D.incoming.K x y / 2| *
          (C * (1 + ‖euclidSite P.z x‖) * (1 + ‖euclidSite P.z y‖) *
            Real.exp (K.r * P.dist (P.g.index x) (P.g.index y))) *
          (scaled P t ht ht1).wt (P.g.index x) 0 J := by
  obtain ⟨C, hC, h⟩ := pairTerm_bd K d
  refine ⟨C, hC, fun P t ht ht1 hcase => ?_⟩
  exact jet_double_sum (Q := scaled P t ht ht1) (N := 8) (f := pairTerm P)
    (fun x y => P.g.A P.D.φ P.D.incoming.K x y / 2) (z := fun x => P.g.index x)
    (c := fun x y => C * (1 + ‖euclidSite P.z x‖) * (1 + ‖euclidSite P.z y‖) *
      Real.exp (K.r * P.dist (P.g.index x) (P.g.index y)))
    (h P t ht ht1 hcase)

