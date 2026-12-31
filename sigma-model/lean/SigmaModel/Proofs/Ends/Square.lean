module

public import SigmaModel.Proofs.Ends.Geometry
public import SigmaModel.Statements.Moves.EndpointSelectors
public import SigmaModel.Statements.Moves.ObservationSelectors
public import SigmaModel.Statements.Moves.ReplacementAvailability
public import SigmaModel.Proofs.Ends.Availability

/-!
# p.cpt.moves (n=3, last stage, P2:L1684–1754)
The selector of one bond.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

noncomputable section

open Bg.PathGeometry Replace.Compare

theorem ezero_le {R n : ℕ} [NeZero R] (d : Tests) (q : Config (Site R R) n) (x : Site R R) :
    d.Ezero q x ≤ weightedEnergy d.rate q x := by
  unfold Tests.Ezero weightedEnergy
  refine Finset.sum_le_sum fun e _ => ?_
  have h0 : 0 ≤ Real.exp (-d.rate * bondDistance x e) * chord q e ^ p :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  split_ifs
  · have := d.chordCut.bounds (chord q e)
    exact mul_le_of_le_one_right h0 (by linarith)
  · exact h0

theorem reference_translation {R n : ℕ} [NeZero R] (hn : 3 ≤ n) {τ C c : ℝ} (hτ : 0 < τ)
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hU : IsRegularEnergy τ C c U) (hK : IsScalarHessian U K) (hs : ReferenceSymmetry τ U)
    (v x y : Site R R) : K (x + v) (y + v) = K x y := by
  have h := CompactLocalCentres.scalarHessian_permute hn hτ U K hU hK (Equiv.addRight v)
    fun q hq => hs.1 v q hq
  exact congrFun (congrFun h x) y

theorem ends_ball_card_le {R : ℕ} (x : Site R R) (r : ℕ) : (ball x r).card ≤ (2 * r + 1) ^ 2 := by
  unfold ball square
  refine Finset.card_image_le.trans ?_
  simp [pow_two]

/-- Index set of the candidates of one label: the kind, the site and the radius. -/
abbrev SquareIndex {R : ℕ} [NeZero R] (A : Finset (Site R R)) (ρ kf : ℕ) :=
  Bool × Fin (kf + 1) × neighbourhood A ρ

theorem squareIndex_card {R : ℕ} [NeZero R] (e : Bond R) (ρ kf : ℕ) :
    Fintype.card (SquareIndex {e.1, e.tip} ρ kf) ≤ 2 * ((kf + 1) * (2 * (2 * ρ + 1) ^ 2)) := by
  have h : (neighbourhood {e.1, e.tip} ρ).card ≤ 2 * (2 * ρ + 1) ^ 2 := by
    have hsub : neighbourhood {e.1, e.tip} ρ ⊆ ball e.1 ρ ∪ ball e.tip ρ := by
      intro x hx
      obtain ⟨y, hy, hd⟩ := mem_nbhd.mp hx
      rw [dist_comm] at hd
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_union_left _ (mem_ball_of_siteDist hd)
      · rw [Finset.mem_singleton.mp hy] at hd
        exact Finset.mem_union_right _ (mem_ball_of_siteDist hd)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := by have := ends_ball_card_le e.1 ρ; have := ends_ball_card_le e.tip ρ; omega
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
  gcongr

/-- The selector of one bond. -/
def squareSelector {R : ℕ} [NeZero R]
    (F : Site R R → ℕ → (Config (Site R R ⊕ Site R R) 3 → ℝ) →
      MoveRule (Site R R) Empty (Site R R) id noObs 3)
    (w : Bool → Site R R → ℕ → Config (Site R R ⊕ Site R R) 3 → ℝ) (ρ ρ₂ kf : ℕ) (e : Bond R) :
    MoveRule (Site R R) Empty (Site R R) id noObs 3 :=
  MoveRule.mixture e.1 (neighbourhood {e.1, e.tip} ρ₂)
    fun i : SquareIndex {e.1, e.tip} ρ kf => F i.2.2.val i.2.1 (w i.1 i.2.2.val i.2.1)

theorem weightBounds_one_mono {X Y B : Type*} [Fintype X] [Fintype Y] [DecidableEq B]
    {block : X → B} {obs : Y → B} {n : ℕ} {j : MoveRule X Y B block obs n} {b C C' : ℝ}
    (hb : 1 ≤ b) (hC : 1 ≤ C) (h : C ≤ C') (hj : j.WeightBounds 1 C) : j.WeightBounds b C' := by
  have h1 : C * 1 ^ C ≤ C' * b ^ C' := by
    rw [Real.one_rpow, mul_one]
    exact h.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hb (by linarith)))
  exact ⟨hj.1.mono h1, fun r m => (hj.2.1 r m).trans h, fun m => (hj.2.2.1 m).mono h1, hj.2.2.2⟩

/-- One bond, everything except the mass. -/
theorem squareSelector_good {R : ℕ} [NeZero R] {d : Tests} (hd : d.Valid)
    {U : Config (Site R R) 3 → ℝ} {Cw dstar : ℝ}
    {cut : PassProfile 1 2} {a₂ : ℝ} {Bw : ℕ → ℝ} {kf D₁ Dsw : ℕ}
    {w : Bool → Site R R → ℕ → Config (Site R R ⊕ Site R R) 3 → ℝ}
    (hw : ReplacementWeights d U Cw dstar Bw kf D₁ Dsw w) {B₁ B b : ℝ} (hB₁ : 1 ≤ B₁)
    (hB : B₁ ≤ B) (hb : 1 ≤ b)
    {F : Site R R → ℕ → (Config (Site R R ⊕ Site R R) 3 → ℝ) →
      MoveRule (Site R R) Empty (Site R R) id noObs 3}
    (hF : ∀ y r, r ≤ kf → ∀ w, SquareWeight w y r D₁ Bw → (F y r w).SquareRule w y r B₁ kf D₁)
    {ρ ρ₂ k D : ℕ} (hρ : 2 ≤ ρ) (hρ₂ : ρ + 2 * D₁ + 2 * kf + 4 * (d.rcut + 1) ≤ ρ₂)
    (hk : ρ + 1 + 2 * kf ≤ k) (hD : ρ₂ + 1 ≤ D) (e : Bond R) :
    let q := (terminalPassData d a₂ cut : PassData (Site R R) Empty (Site R R) (Bond R) 3)
    let j := squareSelector F w ρ ρ₂ kf e
    (j.IsSelector ∧ j.Local ∧ j.BlockMaps ∧ j.RotationEquivariant ∧
      j.SmoothMaps B ∧ j.WeightBounds b B ∧ j.centre = q.centre e ∧ j.moving.Nonempty ∧
      j.moving ⊆ ball (q.centre e) k ∧ j.patch ⊆ ball (q.centre e) D ∧
      q.patch e ⊆ j.patch ∧ ball (q.centre e) 1 ⊆ j.patch ∧
      ∀ Q ∈ q.cutoffs, (Q ∩ j.moving).Nonempty → Q ⊆ j.patch) ∧
    j.Descends (spinEnergy d U ∘ Prod.fst) {r | r.1 ∈ chart d.τ} (d.δ ^ 20 / 4) ∧
    j.ChordMargin d.τ ∧ j.SpinMoves d U kf Dsw (d.δ ^ 20 / 4) false ∧
    ∀ mark, j.kind mark = .replacement := by
  intro q j
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  set A : Finset (Site R R) := {e.1, e.tip} with hA
  have he : e.1 ∈ A := by simp [hA]
  have hAball : ∀ {x : Site R R} {t : ℕ}, x ∈ neighbourhood A t → siteDist e.1 x ≤ t + 1 := by
    intro x t hx
    obtain ⟨y, hy, hdist⟩ := mem_nbhd.mp hx
    rw [dist_comm] at hdist
    have h1 : siteDist e.1 y ≤ 1 := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [(dist_zero_iff _ _).mpr rfl]; omega
      · rw [Finset.mem_singleton.mp hy]; exact dist_step_le e
    have := dist_triangle e.1 y x
    omega
  let s := fun i : SquareIndex A ρ kf => F i.2.2.val i.2.1 (w i.1 i.2.2.val i.2.1)
  have hi : ∀ i : SquareIndex A ρ kf, (i.2.1 : ℕ) ≤ kf := fun i => by have := i.2.1.2; omega
  have hr := fun i : SquareIndex A ρ kf => hF i.2.2.val i.2.1 (hi i) _
    (hw i.1 i.2.2.val i.2.1 (hi i)).1
  have hne : Nonempty (SquareIndex A ρ kf) :=
    ⟨(true, 0, ⟨e.1, mem_nbhd.mpr ⟨e.1, he, by rw [(dist_zero_iff _ _).mpr rfl]; omega⟩⟩)⟩
  have hmov : ∀ {x}, x ∈ j.moving → ∃ y ∈ neighbourhood A ρ, siteDist y x ≤ 2 * kf := by
    intro x hx
    obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i.2.2.val, i.2.2.2, siteDist_of_mem_ball ((hr i).1.2.2.2.2.2.2.2.1 hx)⟩
  have hsupp : ∀ (r : Config (Site R R) 3 × Config Empty 3) (mark : j.Mark), (r, mark) ∈ j.support →
      ∃ i : SquareIndex A ρ kf, i.2.2.val ∈ j.moving ∧
        (∀ z ∉ ball i.2.2.val i.2.1, r.1 z = (j.map mark r).1 z) ∧
        (∀ f : Bond R, f.1 ∈ ball i.2.2.val i.2.1 ∨ f.tip ∈ ball i.2.2.val i.2.1 →
          chord r.1 f ≤ 3 * d.τ / 32 ∧ chord (j.map mark r).1 f ≤ 3 * d.τ / 32) ∧
        (r.1 ∈ chart d.τ → SpinCertificate d U kf Dsw (d.δ ^ 20 / 4) i.2.2.val r.1
          (j.map mark r).1) := by
    rintro r ⟨i, m⟩ hm
    have hm := (support_mixture (s := s)).mp hm
    have h1 : ∀ z ∉ ball i.2.2.val i.2.1, r.1 z = ((s i).map m r).1 z :=
      fun z hz => ((hr i).2.2.1 r m z hz).symm
    have h2 := (hw i.1 i.2.2.val i.2.1 (hi i)).2.2 r.1 ((s i).map m r).1 ((hr i).2.2.2 r m hm) h1
    exact ⟨i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hr i).1.2.2.2.2.2.2.1⟩, h1, h2.1,
      h2.2⟩
  have hsame : ∀ {r r' : Config (Site R R) 3} {y : Site R R} {t : ℕ},
      (∀ z ∉ ball y t, r z = r' z) → ∀ f : Bond R, ¬(f.1 ∈ ball y t ∨ f.tip ∈ ball y t) →
      r f.1 = r' f.1 ∧ r f.tip = r' f.tip := by
    intro r r' y t h f hf
    push Not at hf
    exact ⟨h _ hf.1, h _ hf.2⟩
  refine ⟨⟨mixture_isSelector fun i => (hr i).1.1, mixture_local (fun i => (hr i).1.2.1) ?_,
    mixture_blockMaps fun i => (hr i).1.2.2.1, mixture_equivariant fun i => (hr i).1.2.2.2.1,
    (mixture_smoothMaps fun i => (hr i).1.2.2.2.2.1).mono (by linarith) hB,
    weightBounds_one_mono hb hB₁ hB (mixture_weightBounds (fun i => (hr i).1.1)
      fun i => (hr i).1.2.2.2.2.2.1), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    have h1 := siteDist_of_mem_ball ((hr i).1.2.2.2.2.2.2.2.2 hx)
    rw [dist_comm] at h1
    exact nbhd_mono (by omega) (nbhd_of_dist i.2.2.2 h1)
  · obtain ⟨i⟩ := hne
    exact ⟨i.2.2.val, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hr i).1.2.2.2.2.2.2.1⟩⟩
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := hmov hx
    have := hAball hy
    have := dist_triangle e.1 y x
    exact mem_ball_of_siteDist (o := e.1) (by omega)
  · intro x hx
    exact mem_ball_of_siteDist (o := e.1) ((hAball hx).trans hD)
  · intro x hx
    exact mem_nbhd.mpr ⟨x, hx, by rw [(dist_zero_iff _ _).mpr rfl]; omega⟩
  · intro x hx
    have := siteDist_of_mem_ball (o := e.1) hx
    rw [dist_comm] at this
    exact mem_nbhd.mpr ⟨e.1, he, by omega⟩
  · intro Q hQ hQne x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨z, hz⟩ := hQne
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    obtain ⟨y, hy, hdist⟩ := hmov hz2
    have h1 := siteDist_of_mem_ball hz1
    have h2 := siteDist_of_mem_ball hx
    have h3 := dist_triangle x c z
    have h4 := dist_triangle x z y
    rw [dist_comm x c] at h3
    rw [dist_comm z y] at h4
    exact nbhd_mono (by omega) (nbhd_of_dist hy (t := siteDist x y) le_rfl)
  · intro r mark hm hor
    obtain ⟨i, _, h1, h2, h3⟩ := hsupp r mark hm
    have hch : ∀ f : Bond R, chord r.1 f < d.τ ∧ chord (j.map mark r).1 f < d.τ := by
      intro f
      by_cases hf : f.1 ∈ ball i.2.2.val i.2.1 ∨ f.tip ∈ ball i.2.2.val i.2.1
      · have := h2 f hf
        constructor <;> linarith
      · have hs := hsame h1 f hf
        have hc : chord r.1 f = chord (j.map mark r).1 f := by
          simp only [chord, hs.1, hs.2]
        rcases hor with h | h
        · exact ⟨h f, hc ▸ h f⟩
        · exact ⟨hc ▸ h f, h f⟩
    have hq : r.1 ∈ chart d.τ := fun f => (hch f).1
    obtain ⟨_, _, _, _, h4, _⟩ := h3 hq
    exact ⟨hq, fun f => (hch f).2, h4⟩
  · intro r mark hm f
    obtain ⟨i, _, h1, h2, _⟩ := hsupp r mark hm
    by_cases hf : f.1 ∈ ball i.2.2.val i.2.1 ∨ f.tip ∈ ball i.2.2.val i.2.1
    · have := h2 f hf
      exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl (hsame h1 f hf)
  · intro r mark hm hq _
    obtain ⟨i, h0, _, _, h3⟩ := hsupp r mark hm
    exact ⟨i.2.2.val, h0, h3 hq, by simp⟩
  · rintro ⟨i, m⟩
    exact (hr i).2.1 m

end
end SigmaModel
