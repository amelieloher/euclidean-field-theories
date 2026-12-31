module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.CopyTelescope
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Terminal

/-! FieldLiftLocal, L7999–L8012: support and projected errors of the two copied fields. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.FieldLiftLocalAux

open FormCalc CostLiftOne

variable {n L J k : ℕ} [NeZero L] {φ : ℝ → ℝ} {T : ℕ → ℕ} [∀ i, NeZero (T i)]

local notation "X" => rectChain T T
local notation "g" => fun _ : ℕ => ordinaryGrid φ L
local notation "Hist" => TorusChain.LocHistory (rectChain T T) J n

/-- The normalized telescope and neighbor-copy estimates, with all arrays in
absolute level coordinates. -/
theorem copy_fields (hn : 3 ≤ n) (hL : 2 ≤ L) (hk : k ≤ J)
    (b Ag : ℕ → ℝ) (β p q Cp : ℝ) (hp : 2 < p) (hCp : 0 ≤ Cp)
    (S : ℕ → ℝ) (a : Site (T 0) (T 0)) (j pad : ℕ)
    (hc : (X).IsCompatible g J) (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hpoint : CopyBudget (φ := φ) (L := L) (n := n) (J := J) (k := k) b β p q Cp S a j)
    (D : ℕ → LiftStepData n L) (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    (R : ℕ → ℝ) (hR : ∀ i < k, 0 ≤ R i)
    (hker : ∀ i < k, ∀ q V x y, (D i).kernel X i q V x y ≠ 0 →
      (X).liftParentDist (g i) i x.1 y.1 ≤ R i)
    (hroom : ∀ i ≤ k, ∑ l ∈ Finset.range k, (L : ℝ)^l * (L+R l) + (10*L^i : ℕ) ≤ pad)
    (o : Lattice) (w : Lattice → ℝ) (u : Amb n)
    (hcell : ∀ z, w z ≠ 0 → square (fieldCorner (T 0) (T 0) (L^k) (o+z)) (L^k) ⊆
      square (a+((pad : ZMod (T 0)),(pad : ZMod (T 0)))) (L^j-2*pad))
    (ρ Cg : ℝ) (hρ : 0 < ρ) (hCg : 0 ≤ Cg)
    (hgrad : let A := terminal (T := T) hk o w u 0
      ∀ i < k, Bg.MixedNorm.squareNorm ((X).locHistoryLaw g b β J) q
        (fun x h => liftAtSite (fun d => delta D g k A i d h) x) ≤
        Cg * ρ^(k-i-1) * (L : ℝ)^(k-i) *
          Bg.MixedNorm.squareNorm ((X).locHistoryLaw g b β J) q
            (liftSpatialGrad ((X).per k).step (fun x h => liftAtSite (fun d => A d h) x))) :
    let A := terminal (T := T) hk o w u 0
    let A' := terminal (T := T) hk o w u (((X).per k).step 0)
    let U := (X).pinHatOne D g b k (fun h : (X).LocHistory k n =>
      (X).fieldRotation ⟨k,Nat.lt_succ_self k⟩ o w u h)
    let V := copyHat g b k A
    let W := copyHat g b k A'
    let Q := square a (L^j)
    let ν := (X).locHistoryLaw (n := n) g b β J
    let G := Bg.MixedNorm.squareNorm ν q
      (liftSpatialGrad ((X).per k).step (fun x h => liftAtSite (fun d => A d h) x))
    let N := Bg.MixedNorm.squareNorm ν q (fun x h => liftAtSite (fun d => A d h-A' d h) x)
    let P := Real.sqrt (Fintype.card (Bg.RotPlane n))
    (eLpNorm (pointProjectionNorm β Q (U-V)) (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
      ENNReal.ofReal (∑ i : Fin k, Cp*P*Cg*(L : ℝ)^k*Real.sqrt (S i/β)*ρ^(k-i.val-1)*G)) ∧
    (eLpNorm (pointProjectionNorm β Q (V-W)) (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
      ENNReal.ofReal (Cp*(L : ℝ)^k*Real.sqrt (S k/β)*P*N)) := by
  intro A A' U V W Q ν G N P
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn g Ag b β J X hc hr).1
  have hAc := terminal_continuous (T := T) hk o w u 0
  have hA'c := terminal_continuous (T := T) hk o w u (((X).per k).step 0)
  have hAf := terminal_future (T := T) hk o w u 0
  have hA'f := terminal_future (T := T) hk o w u (((X).per k).step 0)
  have htop (d : (X).Grp k) (h : Hist) (x : LiftLabel ((X).Grp k) n)
      (y : (X).Grp 0) (hx : terminal hk o w u d x h ≠ 0)
      (hy : owner (φ := φ) (L := L) k y = x.1) :
      y ∈ square (a+((pad : ZMod (T 0)),(pad : ZMod (T 0)))) (L^j-2*pad) := by
    obtain ⟨z,hz,hz'⟩ := terminal_support (by omega : 0 < L) hk hc o w u d h x y hx hy
    exact hcell z hz hz'
  have hker' i (hi : i < k) (q : Hist) x y
      (h : (X).liftHistoryStep D q i x y ≠ 0) :
      (X).liftParentDist (g i) i x.1 y.1 ≤ R i := by
    simp only [TorusChain.liftHistoryStep,dite_eq_left (show i < J by omega)] at h
    exact hker i hi _ _ _ _ h
  have hsup i (hi : i < k) :=
    (support_collar (by omega : 0 < L) hc k hk D A R hR hker' a (L^j) pad (10*L^i)
      (htop 0) (hroom i hi.le)).2 i hi
  have ht := copy_telescope_bound hn hL hk b Ag β p q Cp hp hCp S a j hc hr hpoint D A
    hAc hAf hs ρ Cg hρ hCg hgrad (fun i hi h d y hd hy => hsup i hi h d y hy hd)
  let A0 := fun (h : (X).LocHistory k n) => (X).fieldRotation ⟨k,Nat.lt_succ_self k⟩ o w u h
  have hA0c d : Continuous (fun h => A0 h d) := by
    simpa only [A0, ← terminal_fieldRotation (J := k) (T := T) le_rfl o w u] using
      terminal_continuous (J := k) (T := T) le_rfl o w u 0 d
  have hpre := pinHat_prefix_ae hn g b Ag β hc hr D hk hs A0 hA0c
  have hAeq : (fun h : Hist => A0 (fun j => h (Fin.castLE (by omega) j))) =
      fun h d => A d h := by
    funext h
    unfold A0
    rw [← terminal_fieldRotation (J := k) (T := T) le_rfl o w u]
    rfl
  rw [hAeq, LocReflectionProof.rectangular_marginal_zero T T g b β (by omega)] at hpre
  have hdiff := pointProjection_congr_ae (by omega : 0 < n) β Q
    (hpre.mono fun η hη => congrArg (fun F => F - V η) hη.symm)
  refine ⟨?_,?_⟩
  · have hn' : pointProjectionNorm β Q (U-V) =ᵐ[torusLaw β (T 0) (T 0) n]
        pointProjectionNorm β Q ((X).pinHatOne D g b k (fun h d => A d h)-V) :=
      hdiff.mono fun η hη => congrArg norm hη
    rw [eLpNorm_congr_ae hn']
    exact ht
  · rw [show V-W = copyHat g b k (fun d h => A d h-A' d h) from
      copyHat_sub (by omega) g b Ag hr k A A' hAc hA'c]
    have hfm d : MemLp (fun h => A d h-A' d h) (ENNReal.ofReal q) ν :=
      coeff_memLp _ ((hAc d).sub (hA'c d)) _
    have hff d : (X).IsLocFuture k (fun h => A d h-A' d h) :=
      ⟨((hAc d).sub (hA'c d)).measurable,
        fun h h' he => congrArg₂ (· - ·) ((hAf d).2 he) ((hA'f d).2 he)⟩
    have hsupport h d y (hd : A d h-A' d h ≠ 0)
        (hy : owner (φ := φ) (L := L) k y = d.1) :
        y ∈ square (a+(((10*L^k : ℕ) : ZMod (T 0)), ((10*L^k : ℕ) : ZMod (T 0))))
          (L^j-2*(10*L^k)) := by
      have hsum : 0 ≤ ∑ i ∈ Finset.range k, (L : ℝ)^i * (L+R i) :=
        Finset.sum_nonneg fun i hi => mul_nonneg (by positivity)
          (add_nonneg (by positivity) (hR i (Finset.mem_range.mp hi)))
      have hpad : 10*L^k ≤ pad := by
        exact_mod_cast (le_trans (le_add_of_nonneg_left hsum) (hroom k le_rfl))
      have hy' : y ∈ square (a+((pad : ZMod (T 0)),(pad : ZMod (T 0)))) (L^j-2*pad) := by
        by_cases hA : A d h = 0
        · exact htop (((X).per k).step 0) h d y (by simpa [hA] using hd) hy
        · exact htop 0 h d y hA hy
      have hdist : (Periods.square (T 0) (T 0)).dist y y = 0 :=
        le_antisymm ((ObsEnergy.dist_le _ (z := 0) (by simp)).trans (by simp [euclNorm]))
          (ObsEnergy.dist_nonneg _ _ _)
      exact square_collar a y y hy' (by rw [hdist,zero_add]; exact_mod_cast hpad)
    have hh := hpoint k le_rfl _ hff hfm hsupport
    exact hh.trans (ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc (Cp * (L : ℝ)^k * Real.sqrt (S k/β)) P N]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact CostCopied.squareNorm_labels ν q (fun h d => A d h-A' d h) hfm))

/-- The lifted and copied hats have measurable bounded coordinates and finite
square norms on each conditional fibre. -/
theorem copy_fields_class (hn : 3 ≤ n) (hk : k ≤ J) (b Ag : ℕ → ℝ) (β : ℝ)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (D : ℕ → LiftStepData n L) (hs : ∀ i < k, LiftSmoothKernel ((D i).kernel X i))
    (o : Lattice) (w : Lattice → ℝ) (u : Amb n) (Q : Finset (Site (T 0) (T 0))) :
    let U := (X).pinHatOne D g b k (fun h : (X).LocHistory k n =>
      (X).fieldRotation ⟨k,Nat.lt_succ_self k⟩ o w u h)
    let V := copyHat g b k (terminal (T := T) hk o w u 0)
    let W := copyHat g b k (terminal (T := T) hk o w u (((X).per k).step 0))
    (∀ Z ∈ ({U,V,W} : Set _), Measurable Z ∧
      ∀ η, MemLp (fun q => arr (boxArr Q Z η q)) 2 (condLaw β Q η)) := by
  intro U V W
  have h (d : (X).Grp k) :
      let F := terminal (T := T) hk o w u d
      Measurable (copyHat g b k F) ∧
        ∀ η, MemLp (fun q => arr (boxArr Q (copyHat g b k F) η q)) 2 (condLaw β Q η) :=
    hat_box_class (by omega) g b Ag β hr (fun I h => copyForm g k (terminal hk o w u d) h I)
      (copyForm_continuous g k _ (terminal_continuous hk o w u d)) Q
  have hu : Measurable U ∧ ∀ η, MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η) := by
    let A := terminal (T := T) (J := k) le_rfl o w u 0
    let F x (q : (X).LocHistory k n) := lifted D k A 0 x q
    have hF x : Continuous (F x) :=
      lifted_continuous D le_rfl A (terminal_continuous le_rfl o w u 0) hs (Nat.zero_le k) x
    have hU : U = fun q I => (X).liftHat g b (fun h => pinOne (fun x => F x h) (h 0) I) q := by
      funext q I
      unfold U TorusChain.pinHatOne F lifted
      apply congrArg (fun f : (X).LocHistory k n → ℝ => (X).liftHat g b f q)
      funext h
      exact congrArg (fun A => pinOne ((X).pinProduct D 0 k h *ᵥ A) (h 0) I)
        (terminal_fieldRotation (J := k) (T := T) le_rfl o w u h).symm
    rw [hU]
    exact hat_box_class (J := k) (by omega) g b Ag β (fun i hi => hr i (hi.trans_le hk))
      _ (pinOne_continuous F hF) Q
  intro Z hZ
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hZ
  rcases hZ with rfl | rfl | rfl
  · exact hu
  · exact h 0
  · exact h (((X).per k).step 0)

end SigmaModel.FieldLiftLocalAux
