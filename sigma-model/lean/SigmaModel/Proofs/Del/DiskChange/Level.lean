module

public import SigmaModel.Proofs.Del.DiskChange.Overlap

/-!
# Assembly of p.del.disk
p.del.disk at one level i ≥ k of a fixed chain. P2:L4517-4533.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

/-- The insertion cost of the faces in a square about y, summed over distinct centres. -/
theorem insertion_overlap {R : ℕ} [NeZero R] {Y : Type*} [Fintype Y] (o : Y → Site R R)
    (ho : Function.Injective o) (ρ : ℕ) (ψ : ℝ → ℝ) (D s : ℝ) (frame : Sph 3 → Sph 3)
    (μ : Measure (Spins R 3)) (f : Spins R 3 → ℂ)
    (hself : ∀ p : Site R R, p ∈ testSquare D s p) :
    ∑ y, insertionCostOn ψ D s frame (baseSite D s) μ f
      (Finset.univ.filter fun p => testSquare D s p ⊆ Compact.ball (o y) ρ) ≤
      ((2*ρ+1)^2 : ℕ) * insertionCostOn ψ D s frame (baseSite D s) μ f Finset.univ := by
  unfold insertionCostOn
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (overlap o ho ρ _)
  exact Finset.sum_le_sum_of_subset fun p hp => (Finset.mem_filter.1 hp).2 (hself p)

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

theorem disk_level (hF : DelChildFaces.Stmt) (D : Chain (r.schedule H β R) hs)
    (hleg : ∀ l, ((r.schedule H β R).grid hs false l).Legal)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ)
    (i : Fin ((r.schedule H β R).J+1)) (k b₁ : ℕ) (hki : k ≤ i.val)
    (η C₀ C_radius t₀ window u c A eps δ len ratio scale B M₁ : ℝ) (ρ N : ℕ)
    (ψ : ℝ → ℝ) (frame : Sph 3 → Sph 3) (hA : 0 < A) (_hB : 0 ≤ B)
    (Cb : ℝ≥0∞) (j : Fin ((r.schedule H β R).J+1)) (hj : j.val = i.val-k)
    (laws : letI := (r.schedule H β R).levelNeZero hs false i
      ∀ (y : (r.schedule H β R).LevelSite false i)
        (pair : Measure (Config ((r.schedule H β R).LevelSite false i) 3 ×
          Config ((r.schedule H β R).LevelSite false i) 3)),
      DiskPair (levelOmission (D.laws false) r.t D.b i) b₁ y pair →
      ∃ (o : SiteTower (r.schedule H β R))
        (Λ : Measure (SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R))),
        o i = y ∧
        (∀ l : Fin (r.schedule H β R).J, i.val-k ≤ l.val → l.val < i.val →
          o l.castSucc = refineCorner ((r.schedule H β R).grid hs false l) (o l.succ)) ∧
        (∀ᵐ z ∂Λ, RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i
          (min k i.val) o z.1 z.2) ∧
        Λ.map (fun z => z.1 j) ≤ ENNReal.ofReal A • (D.laws false).LevelLaw r.t D.b j ∧
        Λ.map (fun z => z.2 j) ≤ ENNReal.ofReal A • (D.laws false).LevelLaw r.t D.b j ∧
        pairCost (projected K f i) pair ≤ ENNReal.ofReal A *
          (pairCost (projected K f j) (Λ.map (fun z => (z.1 j,z.2 j))) +
            ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
              (fun l => i.val-k ≤ l.val ∧ l.val < i.val),
              reverseBias D u c K f l (o l.succ)))
    (paths : letI := (r.schedule H β R).levelNeZero hs false j
      ∀ (o : SiteTower (r.schedule H β R)) (u v : SpinTower (r.schedule H β R)),
      RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i k o u v →
      BallPath r.t (Compact.ball (o j) ρ)
        (Finset.univ.filter (fun p => testSquare ratio scale p ⊆ Compact.ball (o j) ρ))
        ((D.laws false).U j) ψ ratio scale frame (eps/2) (2*δ) len N (u j) (v j))
    (env : letI := (r.schedule H β R).levelNeZero hs false j
      ∀ (P faces : Finset ((r.schedule H β R).LevelSite false j)),
      (∀ p ∈ faces, testSquare ratio scale p ⊆ P) →
      ∃ S : Set (Config ((r.schedule H β R).LevelSite false j) 3 ×
          Config ((r.schedule H β R).LevelSite false j) 3), MeasurableSet S ∧
        (∀ q q', BallPath r.t P faces ((D.laws false).U j) ψ ratio scale frame (eps/2)
          (2*δ) len N q q' → (q,q') ∈ S) ∧
        ∀ z ∈ S, BallPath r.t P faces ((D.laws false).U j) ψ ratio scale frame eps δ
          (len+1) (N+2) z.1 z.2)
    (balls : letI := (r.schedule H β R).levelNeZero hs false j
      ∀ (o : (r.schedule H β R).LevelSite false j)
        (faces : Finset ((r.schedule H β R).LevelSite false j)),
      (∀ p ∈ faces, testSquare ratio scale p ⊆ Compact.ball o ρ) →
      ∀ (pair : Measure (Config ((r.schedule H β R).LevelSite false j) 3 ×
          Config ((r.schedule H β R).LevelSite false j) 3)),
      let μ := (D.laws false).LevelLaw r.t D.b j
      let P := Compact.ball o ρ
      pair.map Prod.fst ≤ μ → pair.map Prod.snd ≤ μ →
      (∃ S : Set (Config ((r.schedule H β R).LevelSite false j) 3 ×
          Config ((r.schedule H β R).LevelSite false j) 3), MeasurableSet S ∧
        (∀ᵐ z ∂pair, z ∈ S) ∧ ∀ z ∈ S,
          BallPath r.t P faces ((D.laws false).U j) ψ ratio scale frame eps δ
            (len+1) (N+2) z.1 z.2) →
      pairCost (projected K f j) pair ≤ ENNReal.ofReal B *
          ((∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq (projected K f j) q x) ∂μ) +
            ENNReal.ofReal M₁ *
              insertionCostOn ψ ratio scale frame (baseSite ratio scale) μ
                (projected K f j) faces))
    (hself : letI := (r.schedule H β R).levelNeZero hs false j
      ∀ p : (r.schedule H β R).LevelSite false j, p ∈ testSquare ratio scale p)
    (hmeas : letI := (r.schedule H β R).levelNeZero hs false j
      ∀ x, AEMeasurable (fun q => complexSiteSq (projected K f j) q x)
        ((D.laws false).LevelLaw r.t D.b j))
    (bias : ∀ l : Fin (r.schedule H β R).J, i.val-k ≤ l.val → l.val < i.val →
      letI := (r.schedule H β R).levelNeZero hs false l.succ
      ∑ o, reverseBias D u c K f l o ≤ Cb * ENNReal.ofReal (Ucost D r.φ r.t r.Kvel u c K f l)) :
    letI := (r.schedule H β R).levelNeZero hs false j
    Qcost D r.t b₁ K f i ≤ ENNReal.ofReal A *
      (ENNReal.ofReal A * (ENNReal.ofReal B * (((2*ρ+1)^2 : ℕ) *
        ((∫⁻ q, ∑ x, ENNReal.ofReal (complexSiteSq (projected K f j) q x)
          ∂(D.laws false).LevelLaw r.t D.b j) +
        ENNReal.ofReal M₁ * Jcost (r := r) D ψ ratio scale frame K f j))) +
      Cb * ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
          (fun l => i.val-k ≤ l.val ∧ l.val < i.val),
        ENNReal.ofReal (Ucost D r.φ r.t r.Kvel u c K f l)) := by
  let _ := (r.schedule H β R).levelNeZero hs false i
  let _ := (r.schedule H β R).levelNeZero hs false j
  set μ := (D.laws false).LevelLaw r.t D.b j with hμ
  set F := projected K f j with hFdef
  -- the towers of the zero pair
  have hzero : ∀ y, DiskPair (levelOmission (D.laws false) r.t D.b i) b₁ y 0 := by
    intro y
    exact ⟨by simp,∅,∅,by rw [Measure.map_zero]; exact Measure.zero_le _,
      by rw [Measure.map_zero]; exact Measure.zero_le _⟩
  choose o Λ₀ ho hc _ _ _ _ using fun y => laws y 0 (hzero y)
  have hinj := corner_injective hF hs hleg i k o ho hc
  have hmin : min k i.val = k := min_eq_left hki
  -- one centre
  have one : ∀ y, diskCostAt (levelOmission (D.laws false) r.t D.b i) (projected K f i) b₁ y ≤
      ENNReal.ofReal A * (ENNReal.ofReal A * (ENNReal.ofReal B *
        ((∑ x ∈ Compact.ball (o y j) ρ, ∫⁻ q, ENNReal.ofReal (complexSiteSq F q x) ∂μ) +
          ENNReal.ofReal M₁ * insertionCostOn ψ ratio scale frame (baseSite ratio scale) μ F
            (Finset.univ.filter (fun p => testSquare ratio scale p ⊆
              Compact.ball (o y j) ρ)))) +
        ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
          (fun l => i.val-k ≤ l.val ∧ l.val < i.val), reverseBias D u c K f l (o y l.succ)) := by
    intro y
    unfold diskCostAt
    refine iSup₂_le fun pair hp => ?_
    obtain ⟨o',Λ,h1,h2,h3,h4,h5,h6⟩ := laws y pair hp
    have huniq := corner_unique hs i k o' (o y) (by rw [h1,ho]) h2 (hc y)
    have hoj : o' j = o y j := huniq j (by omega) (by omega)
    refine h6.trans (mul_le_mul_right (add_le_add ?_ ?_) _)
    · -- the lowest level
      let faces := Finset.univ.filter (fun p => testSquare ratio scale p ⊆
        Compact.ball (o y j) ρ)
      have hfaces : ∀ p ∈ faces, testSquare ratio scale p ⊆ Compact.ball (o y j) ρ :=
        fun p hp => (Finset.mem_filter.1 hp).2
      obtain ⟨S,hS,hS1,hS2⟩ := env (Compact.ball (o y j) ρ) faces hfaces
      have hm : Measurable (fun z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) =>
          (z.1 j,z.2 j)) := by fun_prop
      have hSae : ∀ᵐ z ∂Λ.map (fun z => (z.1 j,z.2 j)), z ∈ S := by
        refine (ae_map_iff hm.aemeasurable hS).2 ?_
        filter_upwards [h3] with z hz
        rw [hmin] at hz
        have h7 := paths o' z.1 z.2 hz
        rw [hoj] at h7
        exact hS1 _ _ h7
      refine pairCost_scaled (μ := μ) F hA ?_ ?_ hSae ?_
      · exact (Measure.map_map measurable_fst hm).le.trans h4
      · exact (Measure.map_map measurable_snd hm).le.trans h5
      · intro q hq1 hq2 hqS
        refine (balls (o y j) faces hfaces q hq1 hq2 ⟨S,hS,hqS,hS2⟩).trans ?_
        refine mul_le_mul_right (add_le_add ?_ le_rfl) _
        rw [← lintegral_finsetSum' _ fun x _ => (hmeas x).ennreal_ofReal]
        refine lintegral_mono fun q => ?_
        exact Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
          (fun _ _ => ENNReal.ofReal_add_le) _ _
    · refine Finset.sum_le_sum fun l hl => ?_
      have hl := (Finset.mem_filter.1 hl).2
      rw [huniq l.succ (by simp; omega) (by simp; omega)]
  unfold Qcost diskCost
  refine (Finset.sum_le_sum fun y _ => one y).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_right (mul_le_mul_right ?_ _) _) ?_
  · rw [mul_add]
    refine add_le_add ?_ ?_
    · refine (overlap (fun y => o y j) (hinj j (by omega) (by omega)) ρ _).trans ?_
      rw [lintegral_finsetSum' _ fun x _ => (hmeas x).ennreal_ofReal]
    · refine (mul_le_mul_right (insertion_overlap (fun y => o y j)
        (hinj j (by omega) (by omega)) ρ ψ ratio scale frame μ F hself) _).trans ?_
      rw [← mul_assoc,mul_comm (ENNReal.ofReal M₁),mul_assoc]
      rfl
  · rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hl := (Finset.mem_filter.1 hl).2
    refine le_trans ?_ (bias l hl.1 hl.2)
    have h7 := hinj l.succ (by simp; omega) (by simp; omega)
    let _ := (r.schedule H β R).levelNeZero hs false l.succ
    calc ∑ y, reverseBias D u c K f l (o y l.succ)
        = ∑ z ∈ Finset.univ.image (fun y => o y l.succ), reverseBias D u c K f l z := by
          rw [Finset.sum_image fun a _ b _ h => h7 h]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end SigmaModel.DelDiskChange
