module

public import SigmaModel.Proofs.Screen.PairScore.Average
public import SigmaModel.Proofs.Screen.PairScore.Tile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! The subdivision and weighted hole estimate at each scale, L5939–L5949. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenPairScore

open FormCalc Bg PathGeometry

variable {n t w : ℕ}

theorem TileData.child_collar (P : TileData t w) {Q : Finset (Site t w)} (hQ : Q ⊆ P.D) :
    Q ⊆ P.E ∧ exteriorNeighbours Q ⊆ (P.E : Set (Site t w)) := by
  refine ⟨hQ.trans (P.D_subset_Y.trans P.Y_subset_E), ?_⟩
  rintro z ⟨_, x, hx, i, h | h⟩
  · exact P.Y_collar x (P.D_subset_Y (hQ hx)) z (h ▸ dist_step_le (x,i))
  · exact P.Y_collar x (P.D_subset_Y (hQ hx)) z
      ((dist_comm x z).trans_le (h ▸ dist_step_le (z,i)))

theorem TileData.scalar_exterior (P : TileData t w) (β h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (η : Config (Site t w) n) (q : Config P.Y n) :
    screenScalarInverse β P.I (glue P.Y q η) (fun _ => 1)
        (screenBoxScore β P.X A P.f) (fun _ => h) =
      screenScalarInverse β P.I η (fun _ => 1)
        (screenBoxScore β P.X A P.f) (fun _ => h) := by
  apply scalar_inverse_locality
  · intro z hz
    apply glue_of_notMem
    intro hy
    obtain ⟨_, x, hx, i, he | he⟩ := hz
    · have hd : siteDist z x ≤ 1 := by
        rw [dist_comm z x, he]
        exact dist_step_le (x,i)
      exact (Finset.mem_sdiff.mp hx).2 (P.Y_collar z hy x hd)
    · have hd : siteDist z x ≤ 1 := by rw [he]; exact dist_step_le (z,i)
      exact (Finset.mem_sdiff.mp hx).2 (P.Y_collar z hy x hd)
  · intro p
    apply P.score_depends
    intro x hx
    rw [glue_of_mem p _ hx, glue_of_mem p _ hx]

/-- A square at level j can be partitioned into disjoint squares at level i ≤ j. -/
theorem child_partition {L i j : ℕ} (hL : 2 ≤ L) (hij : i ≤ j)
    (hb : IsScreenBox t w (L ^ j)) (b : Site t w) :
    ∃ (T : Finset (Finset (Site t w))) (a : T → Site t w),
      (∀ z : T, z.val = square (a z) (L ^ i)) ∧
      (∀ z : T, z.val ⊆ square b (L ^ j)) ∧
      (∀ z z' : T, z ≠ z' → Disjoint z.val z'.val) ∧
      (∀ x, x ∈ square b (L ^ j) ↔ ∃ z : T, x ∈ z.val) ∧
      (∑ z : T, (z.val.card : ℝ)) = (square b (L ^ j)).card := by
  classical
  let D := square b (L ^ j)
  let T := screenTiles D b (L ^ i)
  have ht : t = 0 ∨ L ^ j ≤ t := hb.2.1.imp id (fun h => by omega)
  have hw : w = 0 ∨ L ^ j ≤ w := hb.2.2.imp id (fun h => by omega)
  have h := (CostLevelPartition.proof L t w (L ^ j) j hL hb.1 (dvd_refl _) ht hw b).1 i hij
  have he (z : T) : ∃ a, z.val = square a (L ^ i) := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp z.property
    unfold costCell at he
    exact ⟨_, he.symm⟩
  choose a ha using he
  have hsub (z : T) : z.val ⊆ D := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp z.property
    rw [← he]
    exact (h x hx).2.1
  have hfix (z : T) (x : Site t w) (hx : x ∈ z.val) : costCell b (L ^ i) x = z.val := by
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp z.property
    rw [← he] at hx ⊢
    exact (h y hy).2.2.2 x hx
  have hdis (z z' : T) (hne : z ≠ z') : Disjoint z.val z'.val := by
    refine Finset.disjoint_left.mpr fun x hx hx' => hne (Subtype.ext ?_)
    exact (hfix z x hx).symm.trans (hfix z' x hx')
  have hcover (x : Site t w) : x ∈ D ↔ ∃ z : T, x ∈ z.val := by
    constructor
    · intro hx
      exact ⟨⟨costCell b (L ^ i) x, (h x hx).2.2.1⟩, (h x hx).1⟩
    · rintro ⟨z, hz⟩
      exact hsub z hz
  refine ⟨T,a,ha,hsub,hdis,hcover,?_⟩
  have hUnion : Finset.univ.biUnion (fun z : T => z.val) = D := by
    ext x
    simpa using (hcover x).symm
  have hc := Finset.card_biUnion (s := (Finset.univ : Finset T))
    (t := fun z => z.val) (fun z _ z' _ hne => hdis z z' hne)
  rw [hUnion] at hc
  exact_mod_cast hc.symm

/-- The product of the real rotation and score minima at one scale. -/
theorem TileData.scale_product (hSub : CostSub.Stmt) (hTrace : TraceRatioBounds.Stmt)
    (hn : 3 ≤ n) {β B : ℝ} (hβ : 0 < β) (hB : 1 ≤ B)
    {L i j : ℕ} (hL : 2 ≤ L) (hij : i ≤ j) (hb : IsScreenBox t w (L ^ j))
    (P : TileData t w) (b : Site t w) (hD : P.D = square b (L ^ j))
    (A A' : Fin n × Fin n) (hA' : A' ∈ planes n)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β P.X) = μ)
    (M : ℝ) (hbound : ∀ a, square a (L ^ i) ⊆ P.D →
      (∫ η, (β * traceRatio β ((L : ℝ)^i / B) a (L ^ i) η) *
        screenScalarInverse β P.I η (fun _ => 1)
          (screenBoxScore β P.X (planeGen A.1 A.2) P.f) (fun _ => (L : ℝ)^i) ∂μ) ≤ M) :
    let h := (L : ℝ) ^ i
    let R (η : Config (Site t w) n) :=
      minCost (fun _ => h / √β) (boxCls β P.Y (rotation P.D (planeGen A'.1 A'.2)) η)
    let G (η : Config (Site t w) n) :=
      minCost (fun _ => h / √β) (funCls (condLaw β P.I η) (fun q =>
        screenBoxScore β P.X (planeGen A.1 A.2) P.f (glue P.I q η)))
    Integrable (fun η => R η * G η) μ ∧
      (∫ η, R η * G η ∂μ) ≤ ((n : ℝ) - 1) / β * M * P.D.card := by
  intro h R G
  obtain ⟨T, a, ha, hsub, hdis, hcover, hcard⟩ := child_partition hL hij hb b
  let S := screenBoxScore β P.X (planeGen A.1 A.2) P.f
  have hg (η : Config (Site t w) n) :
      G η = screenScalarInverse β P.I η (fun _ => 1) S (fun _ => h) :=
    (scalar_inverse_eq β h P.I S η).symm
  have hGext (η : Config (Site t w) n) (q : Config P.Y n) :
      G (glue P.Y q η) = G η := by
    rw [hg, hg]
    exact P.scalar_exterior β h _ η q
  have hg' := scalar_inverse_bounded (by omega) β h P.I S (box_score_continuous β _ _ _)
  simp_rw [← hg] at hg'
  obtain ⟨hGm, hG₀, C, hGC⟩ := hg'
  have hbound' (z : T) :
      (∫ η, G η * (β * traceRatio β (h / B) (a z) (L ^ i) η) ∂μ) ≤ M := by
    have hs := hsub z
    rw [ha z, ← hD] at hs
    simp_rw [mul_comm (G _), hg]
    exact hbound (a z) hs
  have hμY := gibbs_subset (by omega) β P.Y_subset_X μ hμ
  have hscale := averaged_rotation_product hSub hTrace hn hβ (show 0 < h by
    dsimp [h]; positivity) hB (D := P.D) (Y := P.Y) (show 0 < L ^ i by positivity) T a
    (fun z z' hne => by rw [← ha, ← ha]; exact hdis z z' hne)
    (fun z => by rw [← ha]; exact (hsub z).trans (hD ▸ P.D_subset_Y))
    (fun x => by rw [hD, hcover]; simp_rw [ha])
    A' hA' μ hμY G hGext hGm hG₀ C hGC M hbound'
  simp_rw [← ha] at hscale
  rw [hcard, ← hD] at hscale
  exact hscale

end SigmaModel.ScreenPairScore
