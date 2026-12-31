module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.CellField
public import SigmaModel.Proofs.FieldLimit.LiftLocal.CopyFields
public import SigmaModel.Proofs.FieldLimit.LiftLocal.ProfileBounds

/-! FieldLiftLocal, L7993–L8034: assemble the three estimates at an admitted scale. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FieldLiftLocalAux

open FormCalc CostLiftOne

/-- The local field comparison from the regular-history estimates with all scale
constants chosen before the history and the profile. -/
theorem field_analytic (n : ℕ) (hn : 3 ≤ n) (p : ℝ) (hp : 2 < p)
    (L : ℕ) [NeZero L] (hL : 2 ≤ L) (ζ h : E2 → ℝ)
    (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    (Cp Cg Cch Cs Cr Dc : ℝ) (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg) (hCch : 0 ≤ Cch)
    (hCs : 0 ≤ Cs) (hCr : 0 ≤ Cr) (hDc : 0 ≤ Dc) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℕ → ℕ) [∀ i, NeZero (T i)] (J k : ℕ) (_hk : k ≤ J)
      (φ : ℝ → ℝ) (b S Ag : ℕ → ℝ) (β r m q ρ₁ : ℝ),
      0 < β → 1 ≤ m → 1 ≤ S k → m ≤ L*S k^(1/6 : ℝ) → r = m*(L : ℝ)^k →
      1 ≤ q → 0 < ρ₁ → (∀ i ≤ k, 0 < S i) →
      m * (m⁻¹^2 + m⁻¹/Real.sqrt (S k)) *
        (∑ i ∈ Finset.range k, Real.sqrt (S i/S k)*ρ₁^(k-i-1)) ≤ Cs*(1+L)/m →
      3 ≤ T 0 → 2*L^k ≤ T 0 → 32*m^2 < T k →
      let X := rectChain T T
      let g := fun _ : ℕ => ordinaryGrid φ L
      let ν := X.locHistoryLaw (n := n) g b β J
      X.IsCompatible g J → (∀ i < J, (g i).IsRegular Ag ∧ 0 < b i) →
      (∀ x : X.Grp k, x+(X.per k).step 0 ≠ x) →
      (∀ x : X.Grp k, ∀ i : Fin 2, eLpNorm (fun h : X.LocHistory J n =>
        (h ⟨k,by omega⟩ (x+(X.per k).step i) : Amb n) - h ⟨k,by omega⟩ x)
          (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (Cch/Real.sqrt (S k))) →
      ∀ (D : ℕ → LiftStepData n L), (∀ i < k, LiftSmoothKernel ((D i).kernel X i)) →
      (∀ i < k, ∀ q V x y, (D i).kernel X i q V x y ≠ 0 →
        X.liftParentDist (g i) i x.1 y.1 ≤ Real.log (b i)^18) →
      (∑ i ∈ Finset.range k, (L : ℝ)^i*(L+Real.log (b i)^18)) ≤
        (L : ℝ)^k*Cr*Real.log (2+S k)^18 →
      (∀ F : LiftLabel (X.Grp k) n → X.LocHistory J n → ℝ,
        (∀ a, MemLp (F a) (ENNReal.ofReal q) ν) → ∀ i < k,
        Bg.MixedNorm.squareNorm ν q (fun x h => liftAtSite (fun d => delta D g k F i d h) x) ≤
          Cg*ρ₁^(k-i-1)*(L : ℝ)^(k-i)*
            Bg.MixedNorm.squareNorm ν q
              (liftSpatialGrad (X.per k).step (fun x h => liftAtSite (fun d => F d h) x))) →
      ∀ (ρ : ℝ → ℝ) (c h₀ : ℝ), 0 < h₀ →
      ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k) →
      (∀ a : Site (T 0) (T 0), MobCostDirectionBounds (n := n) (L := L) ρ c β S k a
        (2*p) (Dc*S k^(-(1/3 : ℝ)))) →
      (∀ a : Site (T 0) (T 0), MobTraceEnvelope (n := n) β (S k) a (L^k) h₀
        (2*p) (Dc*S k^(-(1/3 : ℝ)))) →
      (∀ z : Lattice, eLpNorm (fun q : X.LocHistory J n =>
        (q ⟨k,by omega⟩ ((X.per k).proj z) : Amb n) -
          meanDir (q 0) (square (fieldCorner (T 0) (T 0) (L^k) z) (L^k)))
          (ENNReal.ofReal (2*p)) ν ≤ ENNReal.ofReal (Dc/Real.sqrt (S k))) →
      ∀ (o : Lattice) (a : Site (T 0) (T 0)) (j : ℕ),
      CopyBudget (T := T) (n := n) (L := L) (φ := φ) (J := J) (k := k) b β p q Cp S a j →
      ∀ (f : E2 → ℝ) (u : Amb n), ContDiff ℝ 4 f →
      fieldJet 4 f < (⊤ : ℝ≥0∞) → ‖u‖ = 1 →
      let Q := square a (L^j)
      let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
      let R := X.fieldRotation (J := k) ⟨k, Nat.lt_succ_self k⟩ o w u
      let U := X.pointLifted g b (fun q => X.pointLiftedArray D q 0 k (Nat.zero_le _)) R
      let G := fun q : Site (T 0) (T 0) → Amb n =>
        inner ℝ u (fieldSmoothAmbient (L := L) ρ c S k m ζ h f
          (fun x => q (fieldCorner (T 0) (T 0) (L^k) o+x)))
      let pad : ℕ := L^k*(20+⌈C*Real.log (2+S k)^18⌉₊)
      (∀ z, w z ≠ 0 → square (fieldCorner (T 0) (T 0) (L^k) (o+z)) (L^k) ⊆
        square (a+((pad : ZMod (T 0)),(pad : ZMod (T 0)))) (L^j-2*pad)) →
      (∀ q x, x ∉ Q → U q x = 0) ∧
        eLpNorm (fun η => ‖Real.sqrt (pointTime β r) • boxCls β Q (fieldGradient G) η -
          (m/((L : ℝ)^k*Real.sqrt (S k/β))) •
            pointProjection β Q (fun q => oneArr fun x i => U q x i) η‖)
          (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
            ENNReal.ofReal (C/m)*fieldJet 4 f := by
  classical
  obtain ⟨Cw,hCw,hweights⟩ := profile_bounds ζ h hζ hh
  obtain ⟨Cc,hCc,hcell⟩ := cell_field_estimate n hn p hp
  let P := Real.sqrt (Fintype.card (Bg.RotPlane n))
  let Kg := 2*P*(2*Cw+Real.sqrt 2*Cch*Cw)
  let K₁ := Cp*P*Cg*Kg*Cs*(1+L)
  let K₂ := Cp*P*(2*P*Cch*Cw)*L
  let K₃ := Cc*(1+Dc)*Cw*L
  let C := 1+Cr+K₁+K₂+K₃
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁,Kg,P]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂,P]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro T _ J k hk φ b S Ag β r m q ρ₁ hβ hm hSk hmSk hr hq hρ hS hsum
    hR hfit hT X g ν hc hreg hx hch D hs hker hrange hgrad ρ c h₀ hh₀ hy hdir htrace hobs
    o a j hpoint f u hf hj hu Q w R U G pad hcollar
  have hm0 : 0 < m := by linarith
  have hC' : Cr ≤ C := by dsimp [C]; linarith
  let A := terminal (T := T) hk o w u 0
  let A' := terminal (T := T) hk o w u ((X.per k).step 0)
  let t := (L : ℝ)^k * Real.sqrt (S k/β)
  let dGrad := Bg.MixedNorm.squareNorm ν q
    (liftSpatialGrad (X.per k).step (fun x h => liftAtSite (fun d => A d h) x))
  let dNeigh := Bg.MixedNorm.squareNorm ν q (fun x h => liftAtSite (fun d => A d h-A' d h) x)
  let U₀ := X.pinHatOne D g b k R
  let V := copyHat g b k A
  let W := copyHat g b k A'
  let M := (fieldJet 4 f).toReal
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn g Ag b β J X hc hreg).1
  have hroom i (hi : i ≤ k) := collar_room (by omega : 0 < L) hi hC' hrange
  have hroom0 : ∑ i ∈ Finset.range k, (L : ℝ)^i*(L+Real.log (b i)^18) ≤ pad := by
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ ((10*L^0 : ℕ) : ℝ))).trans
      (hroom 0 (Nat.zero_le k))
  have hker0 i (hi : i < k) (q : X.LocHistory k n) x y
      (h : X.liftHistoryStep D q i x y ≠ 0) :
      X.liftParentDist (g i) i x.1 y.1 ≤ Real.log (b i)^18 := by
    simp only [TorusChain.liftHistoryStep,dite_eq_left hi] at h
    exact hker i hi _ _ _ _ h
  refine ⟨lifted_field_support (by omega : 0 < L) (fun i hi => hc i (hi.trans_le hk))
    D b o w u (fun i => Real.log (b i)^18) (fun _ _ => by positivity) hker0
    a (L^j) pad hcollar hroom0,?_⟩
  obtain ⟨hfin,hcoord,hwb⟩ := hweights m hm f hf hj
  obtain ⟨hw0,hw1,hw2⟩ := hwb T k hT o
  let E := hfin.toFinset
  have hE (z : Lattice) : z ∈ E ↔ w z ≠ 0 := hfin.mem_toFinset
  have hE0 : ∀ z ∉ E, w z = 0 := fun z hz => by by_contra! h; exact hz ((hE z).2 h)
  have h8 : 8*m^2 < T k :=
    (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 32) (sq_nonneg m)).trans_lt hT
  have hinj := coarse_proj_inj hm k h8 o E
    (fun z hz => hcoord z ((hE z).1 hz))
  have hZ z (hz : z ∈ E) : square (fieldCorner (T 0) (T 0) (L^k) (o+z)) (L^k) ⊆ Q := by
    intro x hx
    have hx' := hcollar z ((hE z).1 hz) hx
    have hd : (Periods.square (T 0) (T 0)).dist x x = 0 :=
      le_antisymm ((ObsEnergy.dist_le _ (z := 0) (by simp)).trans (by simp [euclNorm]))
        (ObsEnergy.dist_nonneg _ _ _)
    have h := square_collar a x x (v := 0) hx' (by rw [hd]; simp)
    simpa only [Q,Nat.cast_zero, Nat.mul_zero,Nat.sub_zero,
      show ((0 : ZMod (T 0)),(0 : ZMod (T 0))) = 0 from rfl, add_zero] using h
  obtain ⟨hGs,hcell'⟩ := hcell L T J k hk φ b Ag β r m hβ hm hr hR hfit hc hreg hx
    ρ c S hSk hy Dc h₀ hDc hh₀ hdir htrace hobs ζ h f u hu o Q E hE0 hinj hZ
  have hmass : Real.sqrt (∑ z : E,w z.val^2) ≤ Cw*M/m := by
    have hmass' : (∑' z, w z^2) = ∑ z ∈ E, w z^2 :=
      tsum_eq_sum (s := E) (fun z hz => by rw [hE0 z hz]; simp)
    rw [Finset.sum_coe_sort E (fun z => w z^2), ← hmass']
    exact hw2
  have hA d : MemLp (A d) (ENNReal.ofReal q) ν :=
    coeff_memLp _ (terminal_continuous hk o w u 0 d) _
  obtain ⟨hd,he⟩ := copy_fields hn hL hk b Ag β p q Cp hp hCp S a j pad hc hreg
    hpoint D hs (fun i => Real.log (b i)^18) (fun _ _ => by positivity) hker hroom o w u
    hcollar ρ₁ Cg hρ hCg (fun i hi => hgrad A hA i hi)
  obtain ⟨hGb,hNb⟩ := terminal_norms hk q hq o w u hu.le
    (Cch/Real.sqrt (S k)) (by positivity) hch
  let d := ∑ i : Fin k, Cp*P*Cg*(L : ℝ)^k*Real.sqrt (S i/β)*ρ₁^(k-i.val-1)*dGrad
  let e := Cp*(L : ℝ)^k*Real.sqrt (S k/β)*P*dNeigh
  let fErr := m*Cc*(1+Dc)*S k^(-(1/6 : ℝ))*Real.sqrt (∑ z : E,w z.val^2)
  have hd0 : 0 ≤ d := by dsimp [d,P,dGrad,Bg.MixedNorm.squareNorm]; positivity
  have he0 : 0 ≤ e := by dsimp [e,t,P,dNeigh,Bg.MixedNorm.squareNorm]; positivity
  have hf0 : 0 ≤ fErr := by dsimp [fErr]; positivity
  have ht : 0 < t := mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) _)
    (Real.sqrt_pos.mpr (div_pos (by linarith) hβ))
  have hclass := copy_fields_class hn hk b Ag β hreg D hs o w u Q
  have hGclass := gradient_box_class (by omega : 0 < n) β Q G hGs
  have hAll : ∀ Z ∈ ({fieldGradient G,U₀,V,W} : Set _),
      Measurable Z ∧ ∀ η, MemLp (fun q => arr (boxArr Q Z η q)) 2 (condLaw β Q η) := by
    intro Z hz
    rcases (Set.mem_insert_iff.mp hz) with rfl | hZ'
    · exact hGclass
    · exact hclass Z hZ'
  have hres := FieldLiftCopy.proof n (T 0) β (pointTime β r) (m/t) p Q
    (by unfold pointTime; positivity) (by positivity) hp (fieldGradient G) U₀ V W
    hAll d e fErr hd0 he0 hf0 hd he hcell'
  have hU : (fun q => oneArr fun x i => U q x i) = U₀ := pointLifted_eq_pinHat D g b k R
  rw [hU]
  refine hres.trans ?_
  rw [← ENNReal.ofReal_toReal hj.ne, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb := three_error_budget hm hSk hβ hρ hmSk hCp hCg hCch hCs hCc.le hCw.le hDc hCr
    (Real.sqrt_nonneg _) ENNReal.toReal_nonneg S hS hsum _ _ _ _ _ hmass hw0 hw1 hGb hNb
  have heq : e = Cp*t*P*dNeigh := by dsimp [e,t]; ring
  rw [heq]
  exact hb

end SigmaModel.FieldLiftLocalAux
