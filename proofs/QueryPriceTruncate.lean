import QueryDeadlinePrice
namespace QueryDiscount.Deadline.Price

/-- After subtracting a common affine asymptote, all residuals are in
[-C,0]. A chord ending beyond K costs at most C*s/K to truncate. -/
theorem truncate_chord (x s K y C v w z : ℝ)
    (xn : 0≤x) (xs : x≤s) (sk : s≤K) (xk : x<K) (ky : K≤y)
    (v0 : -C≤v) (v1 : v≤0) (w0 : -C≤w) (w1 : w≤0) (z0 : -C≤z) (z1 : z≤0) :
    v+(s-x)/(K-x)*(w-v) ≤ v+(s-x)/(y-x)*(z-v)+C*s/K := by
  let a := (s-x)/(K-x)
  let b := (s-x)/(y-x)
  have kp : 0<K := xn.trans_lt xk
  have ap : 0≤a := div_nonneg (sub_nonneg.mpr xs) (by linarith)
  have bp : 0≤b := div_nonneg (sub_nonneg.mpr xs) (by linarith)
  have ba : b≤a := div_le_div_of_nonneg_left (sub_nonneg.mpr xs) (by linarith) (by linarith)
  have lim : a≤s/K := by
    apply (div_le_div_iff₀ (by linarith : 0<K-x) kp).mpr
    nlinarith [mul_nonneg xn (sub_nonneg.mpr sk)]
  have p := mul_le_mul_of_nonneg_left (by linarith : w-v≤C) (sub_nonneg.mpr ba)
  have q := mul_le_mul_of_nonneg_left (by linarith : w-z≤C) bp
  have c := mul_le_mul_of_nonneg_left lim (by linarith : 0≤C)
  change v+a*(w-v)≤v+b*(z-v)+C*s/K
  calc
    _ ≤ v+b*(z-v)+C*a := by nlinarith only [p,q]
    _ ≤ v+b*(z-v)+C*(s/K) := by linarith only [c]
    _ = _ := by ring
#print axioms truncate_chord
end QueryDiscount.Deadline.Price
