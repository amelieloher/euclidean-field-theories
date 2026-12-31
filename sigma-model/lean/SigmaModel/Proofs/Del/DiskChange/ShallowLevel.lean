module

public import SigmaModel.Proofs.Del.DiskChange.ShallowTools

/-!
# Assembly of p.del.disk
p.del.disk at one level i < k of a fixed chain. P2:L4529-4532.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

/-- The radius of the difference after i reverse steps to level zero. -/
noncomputable def shallowRadius (L : ℕ) (η C_radius C₀ τzero t₀ : ℝ) (b₁ i : ℕ) : ℕ :=
  let a := Nat.ceil (refineRadius L η C_radius b₁ (i-1)*(L : ℝ)^(i-1))
  2*(L*(2*(a+Nat.ceil (C₀*(1+Real.log ((2+(((2*a+1)^2 : ℕ) : ℝ))/
    (reverseTolerance η i*reverseAccuracy L τzero t₀ i))))))+3*L)

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

theorem refined_agree (hF : DelChildFaces.Stmt) (D : Chain (r.schedule H β R) hs)
    (hleg : ∀ l, ((r.schedule H β R).grid hs false l).Legal) (hL : 0 < L)
    {t : Tests} {φ : ℝ → ℝ} {b₁ : ℕ} {η C₀ C_radius τzero t₀ window : ℝ}
    (hη : 0 < η) (hC₀ : 0 < C₀) (hτ : 0 < τzero) (ht₀ : 0 < t₀)
    (i : Fin ((r.schedule H β R).J+1)) (hi : 1 ≤ i.val) (o : SiteTower (r.schedule H β R))
    (u v : SpinTower (r.schedule H β R))
    (h : RefinedPair D φ t b₁ η C₀ C_radius τzero t₀ window i i.val o u v)
    (j : Fin ((r.schedule H β R).J+1)) (hj : j.val = 0) :
    letI := (r.schedule H β R).levelNeZero hs false j
    agreesOff (Compact.ball (o j) (shallowRadius L η C_radius C₀ τzero t₀ b₁ i.val))
      (u j) (v j) := by
  have hJ : 0 < (r.schedule H β R).J := by have := i.isLt; omega
  let l : Fin (r.schedule H β R).J := ⟨0,hJ⟩
  obtain rfl : j = l.castSucc := Fin.ext hj
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  obtain ⟨-,-,-,h4⟩ := h
  obtain ⟨h5,h6,-⟩ := h4 l (by omega) (by simp only [l]; omega)
  intro x hx
  refine h6 x fun hx' => hx ?_
  rw [h5]
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have he : 0 < reverseTolerance η i.val := by unfold reverseTolerance; positivity
  have ha : 0 < reverseAccuracy L τzero t₀ i.val := by
    unfold reverseAccuracy; exact lt_min ht₀ (by positivity)
  refine DelPairedReverse.ball_mono ?_ (children_ball hF (hleg l) (o l.succ) _ _ x hx')
  have hw := reverseWidth_le hC₀ he ha (Compact.ball (o l.succ) (Nat.ceil
    (refineRadius L η C_radius b₁ (i.val-1)*(L : ℝ)^(i.val-1)))) (DelPairedReverse.card_ball _ _)
  have h9 := Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left L
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hw (Nat.ceil
      (refineRadius L η C_radius b₁ (i.val-1)*(L : ℝ)^(i.val-1)))))) (3*L))
  exact h9

theorem shallow_level (hF : DelChildFaces.Stmt) (D : Chain (r.schedule H β R) hs)
    (hleg : ∀ l, ((r.schedule H β R).grid hs false l).Legal) (hL : 0 < L)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ)
    (i : Fin ((r.schedule H β R).J+1)) (hi : 1 ≤ i.val) (k b₁ : ℕ) (hki : i.val < k)
    (η C₀ C_radius t₀ window u c A v : ℝ) (M : ℝ≥0∞) (radius : ℕ)
    (hη : 0 < η) (hC₀ : 0 < C₀) (hτ : 0 < r.τzero) (ht₀ : 0 < t₀) (hA : 0 < A)
    (hv : 0 < v) (hv1 : v < 1)
    (hrad : shallowRadius L η C_radius C₀ r.τzero t₀ b₁ i.val ≤ radius)
    (Cb : ℝ≥0∞) (j : Fin ((r.schedule H β R).J+1)) (hj : j.val = 0)
    (E : (r.schedule H β R).LevelSite false j → ℝ≥0∞)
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
    (micro : letI := (r.schedule H β R).levelNeZero hs false j
      ∀ (o : (r.schedule H β R).LevelSite false j)
        (ν : Measure (Config ((r.schedule H β R).LevelSite false j) 3 ×
          Config ((r.schedule H β R).LevelSite false j) 3)),
      (∀ᵐ z ∂ν, agreesOff (Compact.ball o radius) z.1 z.2) →
      ν.map Prod.fst ≤ (D.laws false).LevelLaw r.t D.b j →
      ν.map Prod.snd ≤ (D.laws false).LevelLaw r.t D.b j →
      pairCost (projected K f j) ν ≤ M *
        ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist o x))*E x)
    (bias : ∀ l : Fin (r.schedule H β R).J, i.val-k ≤ l.val → l.val < i.val →
      letI := (r.schedule H β R).levelNeZero hs false l.succ
      ∑ o, reverseBias D u c K f l o ≤ Cb * ENNReal.ofReal (Ucost D r.φ r.t r.Kvel u c K f l)) :
    letI := (r.schedule H β R).levelNeZero hs false j
    Qcost D r.t b₁ K f i ≤ ENNReal.ofReal A *
      (ENNReal.ofReal A * (M * (ENNReal.ofReal ((4/v)^2) * ∑ x, E x)) +
      Cb * ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
          (fun l => i.val-k ≤ l.val ∧ l.val < i.val),
        ENNReal.ofReal (Ucost D r.φ r.t r.Kvel u c K f l)) := by
  let _ := (r.schedule H β R).levelNeZero hs false i
  let _ := (r.schedule H β R).levelNeZero hs false j
  set μ := (D.laws false).LevelLaw r.t D.b j with hμ
  set F := projected K f j with hFdef
  have hzero : ∀ y, DiskPair (levelOmission (D.laws false) r.t D.b i) b₁ y 0 := by
    intro y
    exact ⟨by simp,∅,∅,by rw [Measure.map_zero]; exact Measure.zero_le _,
      by rw [Measure.map_zero]; exact Measure.zero_le _⟩
  choose o Λ₀ ho hc _ _ _ _ using fun y => laws y 0 (hzero y)
  have hinj := corner_injective hF hs hleg i k o ho hc
  have hmin : min k i.val = i.val := min_eq_right hki.le
  have one : ∀ y, diskCostAt (levelOmission (D.laws false) r.t D.b i) (projected K f i) b₁ y ≤
      ENNReal.ofReal A * (ENNReal.ofReal A * (M *
        ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist (o y j) x))*E x) +
        ∑ l ∈ (Finset.univ : Finset (Fin (r.schedule H β R).J)).filter
          (fun l => i.val-k ≤ l.val ∧ l.val < i.val), reverseBias D u c K f l (o y l.succ)) := by
    intro y
    unfold diskCostAt
    refine iSup₂_le fun pair hp => ?_
    obtain ⟨o',Λ,h1,h2,h3,h4,h5,h6⟩ := laws y pair hp
    have huniq := corner_unique hs i k o' (o y) (by rw [h1,ho]) h2 (hc y)
    have hoj : o' j = o y j := huniq j (by omega) (by omega)
    refine h6.trans (mul_le_mul_right (add_le_add ?_ ?_) _)
    · have hm : Measurable (fun z : SpinTower (r.schedule H β R) × SpinTower (r.schedule H β R) =>
          (z.1 j,z.2 j)) := by fun_prop
      let S : Set (Config ((r.schedule H β R).LevelSite false j) 3 ×
          Config ((r.schedule H β R).LevelSite false j) 3) :=
        {z | agreesOff (Compact.ball (o y j) radius) z.1 z.2}
      have hSm : MeasurableSet S := by
        have he : S = ⋂ x, {z | x ∉ Compact.ball (o y j) radius → z.1 x = z.2 x} := by
          ext z; simp [S,agreesOff]
        rw [he]
        refine MeasurableSet.iInter fun x => ?_
        by_cases hx : x ∈ Compact.ball (o y j) radius
        · simp [hx]
        · simp only [hx,not_false_eq_true,forall_const]
          exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
      have hSae : ∀ᵐ z ∂Λ.map (fun z => (z.1 j,z.2 j)), z ∈ S := by
        refine (ae_map_iff hm.aemeasurable hSm).2 ?_
        filter_upwards [h3] with z hz
        rw [hmin] at hz
        have h7 := refined_agree hF D hleg hL hη hC₀ hτ ht₀ i hi o' z.1 z.2 hz j hj
        rw [hoj] at h7
        exact fun x hx => h7 x fun h8 => hx (DelPairedReverse.ball_mono hrad h8)
      refine pairCost_scaled (μ := μ) F hA ?_ ?_ hSae ?_
      · exact (Measure.map_map measurable_fst hm).le.trans h4
      · exact (Measure.map_map measurable_snd hm).le.trans h5
      · intro q hq1 hq2 hqS
        exact micro (o y j) q hqS hq1 hq2
    · refine Finset.sum_le_sum fun l hl => ?_
      have hl := (Finset.mem_filter.1 hl).2
      rw [huniq l.succ (by simp; omega) (by simp; omega)]
  unfold Qcost diskCost
  refine (Finset.sum_le_sum fun y _ => one y).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine add_le_add (mul_le_mul_right (mul_le_mul_right ?_ _) _) ?_
  · exact weight_overlap (fun y => o y j) (hinj j (by omega) (by omega)) hv hv1 E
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
