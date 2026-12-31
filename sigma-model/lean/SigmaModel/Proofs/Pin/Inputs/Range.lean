module

public import SigmaModel.Proofs.Pin.Inputs.RangeGeometry
public import SigmaModel.Proofs.Pin.Inputs.RangeRecursion

/-! Range of the primitive and every intermediate lift or copy (L4587, L4699). -/

public section

namespace SigmaModel.PinInputs

open LiftInitial Tools LiftChordProof

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
variable {k : Fin (J+1)} {φ : ℝ → ℝ} {ρ H₀ : ℝ}
variable (H : KernelData R X k φ ρ H₀)
variable (S : Set (X.Grp k)) (r : ℕ → ℝ)

local notation "g" => (fun _ : ℕ => ordinaryGrid φ L)
local notation "Q" => (fun i => X.pinInside R.grid i (X.pinNear R.grid k S (r i)))

include H in
private theorem collar_step (hL : 2 ≤ L) {i : ℕ} (hi : i < k.val)
    (hr : r (i+1) + (L : ℝ)^i * (Real.log (R.lift i).strength^22 + L + 2) ≤ r i)
    {x : X.Grp i} {Y : X.Grp (i+1)} (hY : Y ∈ Q (i+1))
    (hx : X.liftParentDist (R.lift i).grid i x Y ≤ Real.log (R.lift i).strength^22) :
    x ∈ Q i := by
  have hc : X.IsCompatible g J := H.grid_eq ▸ H.compatible
  change X.pinDescendants R.grid i {x} ⊆ X.pinNear R.grid k S (r i)
  intro z hz
  rw [H.grid_eq] at hz
  have hzx : ancestor0 X g i z = x :=
    (mem_descendants_iff (φ := φ) i {x} z).mp hz
  obtain ⟨y,hy,hd⟩ := descendant_parent_dist (φ := φ) (by omega : 0 < L) hc
    (by have := k.isLt; omega : i < J) z Y
  have hdy : y ∈ X.pinDescendants R.grid (i+1) {Y} := by
    rw [H.grid_eq]
    exact (mem_descendants_iff (φ := φ) (i+1) {Y} y).mpr hy
  have hY' : X.pinDescendants R.grid (i+1) {Y} ⊆ X.pinNear R.grid k S (r (i+1)) := hY
  obtain ⟨v,hv,hvy⟩ := hY' hdy
  refine ⟨v,hv,(dist_triangle (X.per 0) z y v).trans ?_⟩
  rw [hzx] at hd
  rw [H.match_grid i hi, H.grid_eq] at hx
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left hx (L : ℝ)) 2)
    (show 0 ≤ (L : ℝ)^i by positivity)
  have hmul' : (L : ℝ)^i * (X.liftParentDist (g i) i x Y + L + 2) ≤
      (L : ℝ)^i * (Real.log (R.lift i).strength^22 + L + 2) := by
    gcongr
  linarith only [hr,hvy,hd,hmul']

include H in
private theorem copy_near (hL : 2 ≤ L) (i : ℕ) (hi : i < k.val) (x : X.Grp i) :
    X.liftParentDist (R.lift i).grid i x ((X.per i).blockOf (R.grid i) (X.per (i+1)) x) ≤
      Real.log (R.lift i).strength^22 := by
  have hh : i < J := by have := k.isLt; omega
  have hg : (R.grid i).IsLawful := by
    rw [H.grid_eq]
    exact ordinaryGrid_isLawful φ (by omega)
  rw [H.match_grid i hi, parentDist_eq_place X _ _ (H.compatible i hh)]
  have h := place_near_parent hg (X.per i) (X.per (i+1)) (H.compatible i hh) x
  have hs : (R.grid i).side = L := by rw [H.grid_eq]; rfl
  rw [hs] at h
  have hl := H.log_large i hi
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  exact h.trans (hl.trans (le_self_pow₀ (by linarith) (by decide)))

omit [NeZero L] in
private theorem inside_mono (i : ℕ) {u v : ℝ} (huv : u ≤ v) :
    X.pinInside R.grid i (X.pinNear R.grid k S u) ⊆
      X.pinInside R.grid i (X.pinNear R.grid k S v) := by
  intro x hx z hz
  obtain ⟨y,hy,hd⟩ := hx hz
  exact ⟨y,hy,hd.trans huv⟩

include H in
theorem range_at_of_radii (hL : 2 ≤ L)
    (hrk : 0 ≤ r k)
    (hr : ∀ i < k.val, r (i+1) + (L : ℝ)^i *
      (Real.log (R.lift i).strength^22 + L + 2) ≤ r i)
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (hA : ∀ q, PinOneSupport S (A q)) (B : ℕ → ℝ) (Cr : ℝ)
    (hbound : ∀ i ≤ k.val, r i ≤ Cr * (L : ℝ)^k.val * (1 + Real.log (B k))^30) :
    PinRangeAt R X B k A S Cr := by
  have htop : S ⊆ Q k := by
    intro x hx z hz
    refine ⟨z, ?_, ?_⟩
    · change cast (congrArg X.Grp (Nat.zero_add k.val))
        (X.liftAncestor R.grid 0 k z) ∈ S
      change cast (congrArg X.Grp (Nat.zero_add k.val))
        (X.liftAncestor R.grid 0 k z) ∈ ({x} : Set (X.Grp k)) at hz
      exact (Set.mem_singleton_iff.mp hz).symm ▸ hx
    · have he := ObsTorus.dist_le (X.per 0) (x := z) (y := z) (z := 0) (by simp)
      exact he.trans (by simpa [euclNorm] using hrk)
  have hA' : ∀ q, PinOneSupport (Q k) (A q) := by
    intro q a ha
    exact hA q a (fun he => ha (htop he))
  have hnear : ∀ i < k.val, ∀ x Y, x ∉ Q i → Y ∈ Q (i+1) →
      Real.log (R.lift i).strength^22 < X.liftParentDist (R.lift i).grid i x Y := by
    intro i hi x Y hx hY
    exact lt_of_not_ge fun h => hx (collar_step H S r hL hi (hr i hi) hY h)
  have hmono (i : ℕ) (hi : i ≤ k.val) := inside_mono (R := R) S i (hbound i hi)
  intro q
  constructor
  · intro i hi
    refine ⟨?_,?_⟩
    · intro a ha
      exact error_support H Q hnear A hL hA' q i hi a (fun he => ha (hmono i hi.le he))
    · intro a b hab
      apply tensor_support H Q hnear A hL hA' q i hi a b
      exact hab.imp (fun ha he => ha (hmono i hi.le he)) (fun hb he => hb (hmono i hi.le he))
  · intro l j hlj hj x hp hend i hi
    have hi' := Finset.mem_Icc.mp hi
    have hjQ : x j ∈ Q j := by
      by_cases h : j = k.val
      · subst j
        simp only [cast_eq] at hend
        exact htop hend
      · have hjk : j < k.val := lt_of_le_of_ne hj h
        have hjJ : j < J := by have := k.isLt; omega
        simp only [dite_eq_right h, dite_eq_left hjJ] at hend
        rcases hend with ⟨a,ha⟩ | ⟨a,b,t,hab⟩
        · by_contra hn
          exact ha (error_support H Q hnear A hL hA' q ⟨j,hjJ⟩ hjk (x j,a) hn)
        · by_contra hn
          exact hab (tensor_support H Q hnear A hL hA' q ⟨j,hjJ⟩ hjk
            (x j,a) (t,b) (Or.inl hn))
    have hpath : ∀ u ≤ j, l ≤ u → x u ∈ Q u := by
      intro u hu
      refine Nat.decreasingInduction (motive := fun v _ => l ≤ v → x v ∈ Q v)
        (fun v hv ih => ?_) (fun _ => hjQ) hu
      intro hlv
      have hvk := hv.trans_le hj
      have hY := ih (by omega)
      have hstep := hp v (Finset.mem_Ico.mpr ⟨hlv,hv⟩)
      have hdist : X.liftParentDist (R.lift v).grid v (x v) (x (v+1)) ≤
          Real.log (R.lift v).strength^22 := by
        rcases hstep with ⟨a,b,he⟩ | he
        · have hvJ : v < J := by have := k.isLt; omega
          simp only [TorusChain.liftHistoryStep, dite_eq_left hvJ] at he
          have hle : X.liftParentDist (R.lift v).grid v (x v) (x (v+1)) ≤
              Real.log (R.lift v).strength^18 :=
            le_of_not_gt fun hg => he (H.range v hvk (x v,a) (x (v+1),b) hg _ _)
          have hl : (1:ℝ) ≤ Real.log (R.lift v).strength :=
            (by exact_mod_cast (show 1 ≤ L by omega) : (1:ℝ) ≤ L).trans (H.log_large v hvk)
          exact hle.trans (pow_le_pow_right₀ hl (by decide))
        · rw [← he]
          exact copy_near H hL v hvk (x v)
      exact collar_step H S r hL hvk (hr v hvk) hY hdist
    exact hmono i (hi'.2.trans hj) (hpath i hi'.2 hi'.1)

end SigmaModel.PinInputs

