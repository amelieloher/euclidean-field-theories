module

public import SigmaModel.Proofs.Spin.Accumulation.ScaleBudget
public import SigmaModel.Proofs.Spin.Accumulation.Upper
public import SigmaModel.Proofs.Spin.VarianceBelow.Below

/-! Spatial summation below the terminal cell scale, L3761–L3772. -/

public section

namespace SigmaModel.SpinAccumulation

noncomputable section

open Real SpinPredictionBounds

/-- Clip a scalar to the interval determined by the spatial part of the error. -/
@[expose] def clipError (a e : ℝ) : ℝ := max (-a) (min a e)

theorem clip_bounds {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : |e| ≤ a+b) :
    |clipError a e| ≤ a ∧ |e-clipError a e| ≤ b := by
  rw [abs_le] at he
  unfold clipError
  rw [min_def,max_def]
  split_ifs <;> constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Split the spatial and spatially uniform error terms and use the
lower-range sum estimate for the former. -/
theorem lower_sum {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (a K W M : ℝ) (ha : 0 < a) (hK : 1 ≤ K) (hW : 0 < W)
    (hM : 2*spinNu n 1+6 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j m R : ℕ} [NeZero R] (_hdiv : L^j ∣ R)
    (b B : ℕ → ℝ) (β M₀ A : ℝ) (_s : PrefixScales n L j m b B β M₀)
    (u : Lattice →₀ ℝ) (_hu : u.support ⊆ spinDescendants (L^j) 0 none)
    (w : ℕ → Lattice → ℝ) (_hw : WeightBudget n j m b B w A W)
    (V E : ℕ → Lattice → Lattice → ℝ)
    (_h : ∀ i < j, ∀ x ∈ u.support, ∀ y ∈ u.support,
      let T := Periods.square (R/L^i) (R/L^i)
      let r := T.dist (T.proj (ancestor (fun _ => ordinaryGrid φ L) 0 x i))
        (T.proj (ancestor (fun _ => ordinaryGrid φ L) 0 y i))
      |V i x y| ≤ K*exp (-a*r) ∧
      |E i x y| ≤ K/(B j^2*(1+r)^2)+K*(b i)^(-M)),
    |∑ i ∈ Finset.range j, spinQuadratic (fun x y =>
      ((n:ℝ)-1)*(w i x*w i y/b i-1/B j)*V i x y + w i x*w i y*E i x y) u|
      ≤ C*spinArraySizeSq L j u/(B j)^2 := by
  let Z := (1+2*stiffGamma n L)^spinNu n 1
  have hZ : 0 < Z := rpow_pos_of_pos (by positivity [gamma_pos hn hL]) _
  let K' := K+2+2*Z+W*(Z^2+1)
  have hK' : 0 < K' := by dsimp [K']; positivity
  have hKpart : 0 ≤ W*(Z^2+1) := by positivity
  have hKle : K ≤ K' := by dsimp [K']; linarith
  have hWle : W*(Z^2+1) ≤ K' := by dsimp [K']; linarith
  have hZle : 2*Z ≤ K' := by dsimp [K']; linarith
  have hKtwo : 2 ≤ K' := by dsimp [K']; linarith
  obtain ⟨Cb,hCb,Hb⟩ := SpinVarianceBelow.proof n L hn hL φ a K' ha hK'
  obtain ⟨Ce,hCe,He⟩ := baseline_sum hn hL hM
  refine ⟨Cb+4*K*Ce,by positivity,?_⟩
  intro j m R _ hdiv b B β M₀ A s u hu w hw V E h
  have hBj := s.base_pos hn hL
  have hB₁ := s.mean.terminal.trans (s.mean.B_large hn hL s.depth)
  have hm := mass_nonneg u
  let r (i : ℕ) (x y : Lattice) :=
    let T := Periods.square (R/L^i) (R/L^i)
    T.dist (T.proj (ancestor (fun _ => ordinaryGrid φ L) 0 x i))
      (T.proj (ancestor (fun _ => ordinaryGrid φ L) 0 y i))
  let E₀ i x y := clipError (K/(B j^2*(1+r i x y)^2)) (E i x y)
  have hclip (i : ℕ) (hi : i < j) (x : Lattice) (hx : x ∈ u.support)
      (y : Lattice) (hy : y ∈ u.support) :=
    clip_bounds (show 0 ≤ K/(B j^2*(1+r i x y)^2) by positivity)
      (show 0 ≤ K*(b i)^(-M) by
        exact mul_nonneg (by linarith) (rpow_nonneg (s.mean.b_pos (hi.le.trans s.depth)).le _))
      (h i hi x hx y hy).2
  have hlow := Hb j R hdiv (B j) hB₁ u hu V E₀ w b
    (fun i hi => by
      have hBi := s.anti hn hL hi.le s.depth
      have hbi := (s.mean.compare i (hi.le.trans s.depth)).1
      apply (div_le_iff₀ hK').2
      have hh : 2 ≤ K' := hKtwo
      have := mul_le_mul_of_nonneg_left hh (s.mean.b_pos (hi.le.trans s.depth)).le
      nlinarith)
    (fun i hi x hx y hy => by
      have hp := baseline_pos s hn hL (hi.le.trans s.depth)
      have hz := baseline_low s hn hL hi.le
      have ht : 1 ≤ (1+(j-i : ℕ):ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (j-i)]
      have hγ := gamma_pos hn hL
      refine ⟨(h i hi x hx y hy).1.trans (by gcongr),
        (hclip i hi x hx y hy).1.trans (by gcongr), ?_, ?_⟩
      · refine (hw.value i (hi.le.trans s.depth) x).trans ?_
        calc
          _ ≤ 2*(Z*(1+(j-i : ℕ):ℝ)^spinNu n 1) :=
            mul_le_mul_of_nonneg_left hz (by norm_num)
          _ ≤ _ := by rw [← mul_assoc]; gcongr
      · have hh := hw.pair i (hi.le.trans s.depth) x y
        rw [Nat.sub_eq_zero_of_le hi.le,Nat.cast_zero,add_zero] at hh
        refine hh.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
        have hν := spinNu_nonneg (l := 1) hn
        have hpow : ((1+(j-i : ℕ):ℝ)^spinNu n 1) ^ 2 =
            (1+(j-i : ℕ):ℝ)^(2*spinNu n 1) := by
          rw [← rpow_natCast,← rpow_mul (by positivity)]
          push_cast
          congr 1
          ring
        have hpow' := rpow_le_rpow_of_exponent_le ht (show 2*spinNu n 1 ≤
          2*spinNu n 1+1 by linarith)
        have hpow'' := rpow_le_rpow_of_exponent_le ht (show (1:ℝ) ≤
          2*spinNu n 1+1 by linarith)
        rw [rpow_one] at hpow''
        have ht2 := pow_le_pow_left₀ hp.le hz 2
        change baseline n B j i^2 ≤ (Z*(1+(j-i : ℕ):ℝ)^spinNu n 1)^2 at ht2
        rw [mul_pow,hpow] at ht2
        have h1 := mul_le_mul_of_nonneg_left ht2 hW.le
        have h2 := mul_le_mul_of_nonneg_left hpow' (show 0 ≤ W*Z^2 by positivity)
        have h3 := mul_le_mul_of_nonneg_left hpow'' hW.le
        have h4 := mul_le_mul_of_nonneg_right hWle
          (rpow_nonneg (by positivity : 0 ≤ (1+(j-i : ℕ):ℝ)) (2*spinNu n 1+1))
        nlinarith only [h1,h2,h3,h4])
  let err i := spinQuadratic (fun x y => w i x*w i y*(E i x y-E₀ i x y)) u
  have herror (i : ℕ) (hi : i < j) : |err i| ≤
      mass u^2*(4*K*(baseline n B j i^2*(b i)^(-M))) := by
    have hp := baseline_pos s hn hL (hi.le.trans s.depth)
    apply quadratic_bound
    intro x hx y hy
    rw [abs_mul,abs_mul]
    have hh := mul_le_mul (hw.value i (hi.le.trans s.depth) x)
      (hw.value i (hi.le.trans s.depth) y) (abs_nonneg _) (by positivity)
    exact (mul_le_mul hh (hclip i hi x hx y hy).2 (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hsum := (Finset.abs_sum_le_sum_abs (f := err) (Finset.range j)).trans
    (Finset.sum_le_sum fun i hi => herror i (Finset.mem_range.mp hi))
  have hs : |∑ i ∈ Finset.range j, err i| ≤
      4*K*Ce*spinArraySizeSq L j u/(B j)^2 := by
    have hnon (i : ℕ) (hi : i ∈ Finset.range m) :
        0 ≤ baseline n B j i^2*(b i)^(-M) :=
      mul_nonneg (sq_nonneg _) (rpow_nonneg (s.mean.b_pos (Finset.mem_range.mp hi).le).le _)
    have htail := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono s.depth)
      (fun i hi _ => hnon i hi)).trans (He b B β M₀ j m s)
    calc
      _ ≤ _ := hsum
      _ = mass u^2*4*K*∑ i ∈ Finset.range j, baseline n B j i^2*(b i)^(-M) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ mass u^2*4*K*(Ce/(B j)^2) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (mass_sq L j u hu)
          (show 0 ≤ 4*K*(Ce/(B j)^2) by positivity)
        convert hh using 1 <;> ring
  have he (i : ℕ) :
      spinQuadratic (fun x y => ((n:ℝ)-1)*(w i x*w i y/b i-1/B j)*V i x y +
        w i x*w i y*E i x y) u =
        spinQuadratic (fun x y => ((n:ℝ)-1)*(w i x*w i y/b i-1/B j)*V i x y +
          w i x*w i y*E₀ i x y) u + err i := by
    rw [← quadratic_add]
    exact quadratic_congr u (fun _ _ _ _ => by ring)
  rw [show (∑ i ∈ Finset.range j, spinQuadratic (fun x y =>
    ((n:ℝ)-1)*(w i x*w i y/b i-1/B j)*V i x y + w i x*w i y*E i x y) u) = _ from
      Finset.sum_congr rfl (fun i _ => he i),Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans ((add_le_add hlow hs).trans_eq (by ring))

end

end SigmaModel.SpinAccumulation


