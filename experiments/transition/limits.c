/* C11, clang/gcc 64-bit. Q = 1/q, R = 1/r. v,w in thousandths.
   Full-grid node indices use at most 31 bits. Only reachable rows generated. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef unsigned long long U;
typedef unsigned __int128 Wide;
#define CHECK(x) if (!(x)) return -__LINE__
static U fourth(U k){return k*k*k*k;}
static inline double root(double a){return __builtin_sqrt(a);}
static double power(double x,double z,int m){
  double v=z;
  for(int j=0;j<8;j++){v=root(v*((m&1)?x:z));m>>=1;}
  return v;
}
static void site(int v,int R,int parity, U *a){
  U ev[3]={91000+3*v,0,3*v}, od[3]={3000-3*v,3000,3000-3*v};
  for(int k=0;k<3;k++)a[k]=(parity ? od[k]:ev[k])*(R-1)+(parity ? ev[k]:od[k]);
}
static int next(U *in,U *out,int law,int R,int par,int Q,int y){
  int mask[3]={0,2,3},j=0;
  U a[3];site(law,R,par,a);
  for(int k=0;k<3;k++){
    U s=0;
    for(int i=0;i<3;i++){
      int t=mask[k]^mask[i]^y;
      s+=in[i]*((t&1)?1:Q-1)*((t&2)?1:Q-1);
    }
    out[k]=s*a[k];
    if(out[k]>out[j]) j=k;
  }
  return j;
}
/* id is a base-(n+1) chart code, prefix is (orientation,even max,odd max).
   Skip zero coefficients when the updated point is exactly on a face. */
API int chunk(int v,int w,int Q,int R,int n,int t,int upper,int start,int limit,int cap,
              int *map,int *codes,int *size,int *ind,double *val){
  int h=n+1, step[4]={h*h*h,h*h,h,1};
  int M=(v==w && t==128)?1:2;
  U coord[65];for(int j=0;j<=n;j++)coord[j]=fourth(j);
  U den=100000ULL*R*Q*Q*coord[n];
  for(int row=start;row<limit && row<*size;row++){
    int u=codes[row],ix[4];
    for(int i=3;i>=0;i--){ix[i]=u%h;u/=h;}
    int s=u/9;
    U in[2][3];
    for(int k=0;k<2;k++){
      int i=(k?u%3:(u/3)%3);
      in[k][i]=coord[n];
      for(int j=0;j<2;j++)in[k][(i+1+j)%3]=coord[ix[2*k+j]];
    }
    int outid=(row-start)*128;
    for(int r=0;r<2;r++)for(int y=0;y<4;y++){
      U out[2][3];int mx[2];
      mx[0]=next(in[s^r],out[0],r?w:v,R,0,Q,y);
      mx[1]=next(in[1^s^r],out[1],r?v:w,R,1,Q,y);
      int code=(r%M*9+mx[0]*3+mx[1])*h*h*h*h;
      double prob[4][2];
      for(int k=0;k<4;k++){
        int i=k/2;
        U a=out[i][(mx[i]+1+k%2)%3], b=out[i][mx[i]];
        CHECK(a>0 && a<=b && b<=3*den);
        int g=(int)(root(root((double)a/b))*n);
        if(g>=n)g=n-1;
        Wide num=(Wide)a*coord[n];
        if((Wide)b*coord[g]>num)g--;
        else if((Wide)b*coord[g+1]<num)g++;
        CHECK(g>=0 && g<n && (Wide)b*coord[g]<=num && num<=(Wide)b*coord[g+1]);
        double l=(double)(num-(Wide)b*coord[g]),f=(double)((Wide)b*coord[g+1]-num);
        if(upper){
          double z=root((double)a/b)*n*n;
          l/=z+g*g;
          f/=z+(g+1)*(g+1);
        }
        prob[k][0]=f/(l+f);prob[k][1]=l/(l+f);
        code+=step[k]*g;
      }
      double x=(double)out[0][mx[0]]/den, z=(double)out[1][mx[1]]/den;
      double base=power(x,z,r?256-t:t);
      for(int b=0;b<16;b++){
        double value=base;
        int col=code;
        for(int k=0;k<4;k++){
          int b1=(b>>k)&1;
          value*=prob[k][b1]; col+=step[k]*b1;
        }
        CHECK(value==0 || (value>1e-150 && value<2));
        int j=0;
        if(value>0){
          j=map[col];
          if(j<0){
            j=(*size)++;
            if(j>=cap)return -999;
            map[col]=j;codes[j]=col;
          }
        }
        val[outid]=value;ind[outid++]=j;
      }
    }
  }
  return *size;
}
API void apply(int rows,int *ind,double *val,double *a,double *b){
  for(int i=0;i<rows;i++){
    double s=0;
    for(int k=i*128;k<(i+1)*128;k++) s+=val[k]*a[ind[k]];
    b[i]=s;
  }
}
